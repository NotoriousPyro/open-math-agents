#!/usr/bin/env bash
# Fix 3 harness (tools/git_merge.sh prepare_group): when the leader's batched fetch of main plus the pull request heads
# fails (GitHub timing out), the heads still missing are taken from the requesting slots' own repositories instead of
# marking those requests ALONE (merge_alone: one fetch and one push each). Also checks that nothing unverified can get
# in that way: a slot whose refs/oma/req/<pr> points at another commit (one that also touches a second file) leaves its
# request missing, so it goes alone and only its pinned head's one file lands.
# Usage: bash test_git_merge_slot_heads.sh <repo checkout>   (run from anywhere; uses /tmp/oma-merge-spool like the
# repository's own tests/test_git_merge_*.sh, so never on a runner where the merger is live)
set -euo pipefail
here=$(cd "${1:?repo checkout}" && pwd)
fixture=$(mktemp -d)
Q=/tmp/oma-merge-spool
cleanup() { rm -rf "$fixture" "$Q"; }
trap cleanup EXIT
rm -rf "$Q"
real_git=$(command -v git)
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
unset GITHUB_WORKSPACE OMA_WRITER_SPACING OMA_MERGE_ALONE || :
fail() { echo "FAIL: $*" >&2; exit 1; }

# A git whose fetch from origin of main together with pull request heads fails, as the 90 s timeout does on GitHub.
# A fetch of main alone, or of one head alone (a worker's own fetch), works.
mkdir -p "$fixture/bin"
cat > "$fixture/bin/git" <<EOF
#!/usr/bin/env bash
fetch=0 main=0 pull=0 origin=0
for a in "\$@"; do
  case "\$a" in fetch) fetch=1 ;; origin) origin=1 ;; *refs/oma/main*) main=1 ;; refs/pull/*) pull=1 ;; esac
done
if (( fetch && origin && main && pull )); then echo "fatal: simulated GitHub fetch timeout" >&2; exit 124; fi
exec "$real_git" "\$@"
EOF
chmod +x "$fixture/bin/git"

N=5
git init -q --bare -b main "$fixture/origin.git"
git init -q -b main "$fixture/seed"
mkdir -p "$fixture/seed/tools" "$fixture/seed/.github" "$fixture/seed/proofs"
cp "$here/tools/merger_spacing.sh" "$here/tools/prooflen.py" "$here/tools/group_commits.py" "$fixture/seed/tools/"
printf '0\n' > "$fixture/seed/.github/merger-push-gap"
echo base > "$fixture/seed/proofs/base.lean"
git -C "$fixture/seed" add -A && git -C "$fixture/seed" commit -qm base
git -C "$fixture/seed" push -q "file://$fixture/origin.git" main
for pr in $(seq 11 $((10 + N))); do
  git -C "$fixture/seed" checkout -q -b "pr$pr" main
  echo "theorem t$pr : True := trivial" > "$fixture/seed/proofs/p$pr.lean"
  git -C "$fixture/seed" add -A && git -C "$fixture/seed" commit -qm "p$pr"
  git -C "$fixture/seed" push -q "file://$fixture/origin.git" "HEAD:refs/pull/$pr/head"
  git -C "$fixture/seed" checkout -q main
done
# A commit that is not any request's pinned head and touches two files (what a moved slot ref could point at).
git -C "$fixture/seed" checkout -q -b evil main
echo "theorem t12 : True := trivial" > "$fixture/seed/proofs/p12.lean"; echo bad > "$fixture/seed/proofs/base.lean"
git -C "$fixture/seed" add -A && git -C "$fixture/seed" commit -qm evil
git -C "$fixture/seed" push -q "file://$fixture/origin.git" "HEAD:refs/heads/evil"
git -C "$fixture/seed" checkout -q main
evil=$(git -C "$fixture/seed" rev-parse evil)

run() {  # $1: "tamper" to point slot 2's request ref at the evil commit once its request is published
  rm -rf "$Q" "$fixture"/work_*; local slot pr pids=() tamper=${1:-}
  for slot in $(seq 1 $N); do
    mkdir -p "$fixture/work_$slot"
    git clone -q "file://$fixture/origin.git" "$fixture/work_$slot/base"
  done
  exec 8> /tmp/oma-git-merge-main.lock
  flock 8   # hold the main lock until every slot has published its request, so one leader sees them all
  for slot in $(seq 1 $N); do
    pr=$((10 + slot))
    ( cd "$fixture/work_$slot" && env PATH="$fixture/bin:$PATH" ${EXTRA_ENV:-} REPO=o/r PR=$pr HEAD_SHA="$(git -C "$fixture/seed" rev-parse "pr$pr")" \
        FPATH=proofs/p$pr.lean MODE=new TITLE="p$pr" bash "$here/tools/git_merge.sh" > "$fixture/work_$slot/out" 2> "$fixture/work_$slot/gm.log" ) &
    pids+=($!)
  done
  for _ in $(seq 300); do [[ $(ls "$Q/req" 2>/dev/null | grep -vc '^\.') == "$N" ]] && break; sleep 0.1; done
  [[ $(ls "$Q/req" | grep -vc '^\.') == "$N" ]] || fail "requests not published"
  if [[ $tamper == tamper ]]; then   # two slots, so at least one of them is not the leader (whose head is local)
    for slot in 2 3; do
      git -C "$fixture/work_$slot/base" fetch -q origin evil
      git -C "$fixture/work_$slot/base" update-ref "refs/oma/req/$((10 + slot))" "$evil"
    done
  fi
  flock -u 8
  local rc=0; for p in "${pids[@]}"; do wait "$p" || rc=1; done
  (( rc == 0 )) || { cat "$fixture"/work_*/gm.log >&2; fail "a slot failed"; }
}
on_main() { git --git-dir="$fixture/origin.git" cat-file -e "main:$1" 2>/dev/null; }

# 1. Every head is taken from its slot: one group commit carries all N merges, nothing goes alone.
run
for pr in $(seq 11 $((10 + N))); do on_main proofs/p$pr.lean || fail "p$pr not on main"; done
grep -h 'group commit:' "$fixture"/work_*/gm.log | grep -q "group commit: $N merges in one push" \
  || { grep -h 'group commit' "$fixture"/work_*/gm.log >&2; fail "not one group of $N"; }
[[ $(git --git-dir="$fixture/origin.git" rev-list --first-parent --count main) == $((N + 1)) ]] || fail "main length"
for c in $(git --git-dir="$fixture/origin.git" rev-list --first-parent -n $N main); do
  [[ $(git --git-dir="$fixture/origin.git" rev-list --parents -n1 "$c" | wc -w) == 3 ]] || fail "$c is not a two-parent merge"
  [[ $(git --git-dir="$fixture/origin.git" diff-tree -r --name-only --no-commit-id "$c^1" "$c" | wc -l) == 1 ]] || fail "$c changes more than one file"
done
echo "1. heads from slots after a failed GitHub fetch: one group of $N, ok"

# 2. Slot refs that moved to another commit (one that also changes base.lean): those requests are not built from it
#    (their pinned head is still missing: ALONE, merged alone with that head), the others still go in one group, and
#    every commit on main is a two-parent merge of a pinned head that changes exactly its one file.
git --git-dir="$fixture/origin.git" update-ref refs/heads/main "$(git -C "$fixture/seed" rev-parse main)"
run tamper
for pr in $(seq 11 $((10 + N))); do on_main proofs/p$pr.lean || fail "p$pr not on main (tamper)"; done
[[ $(git --git-dir="$fixture/origin.git" show main:proofs/base.lean) == base ]] || fail "the moved ref's commit got in"
size=$(grep -h 'group commit:' "$fixture"/work_*/gm.log | grep -oE 'group commit: [0-9]+' | awk '{print $3}' | sort -n | tail -1)
(( size >= N - 2 && size <= N - 1 )) || fail "group of $size, expected $((N - 2))-$((N - 1))"
while read -r c s; do
  pr=${s##*(#}; pr=${pr%)}
  [[ $(git --git-dir="$fixture/origin.git" rev-parse "$c^2") == "$(git -C "$fixture/seed" rev-parse "pr$pr")" ]] || fail "#$pr: not its pinned head"
  [[ $(git --git-dir="$fixture/origin.git" diff-tree -r --name-only --no-commit-id "$c^1" "$c") == "proofs/p$pr.lean" ]] || fail "#$pr: other files"
done < <(git --git-dir="$fixture/origin.git" log --first-parent -n $N --format='%H %s' main)
echo "2. moved slot refs: group of $size, the rest alone with their pinned heads, base.lean untouched, ok"

# 3. Same as 1 through the trusted builder (tools/group_commits.py, which re-reads and verifies the whole chain).
git --git-dir="$fixture/origin.git" update-ref refs/heads/main "$(git -C "$fixture/seed" rev-parse main)"
mkdir -p "$fixture/base/.github" && echo "use 56 $(( $(date +%s) + 3600 ))" > "$fixture/base/.github/merger-group-build"
: > "$fixture/merger_out.txt"
EXTRA_ENV="GITHUB_WORKSPACE=$fixture" run
for pr in $(seq 11 $((10 + N))); do on_main proofs/p$pr.lean || fail "p$pr not on main (group_commits.py)"; done
grep -h 'group commit:' "$fixture"/work_*/gm.log | grep -q "group commit: $N merges in one push.*builder=group" \
  || { grep -h 'group commit' "$fixture"/work_*/gm.log >&2; fail "not one verified group of $N"; }
! grep -q 'writer fallback' "$fixture/merger_out.txt" || fail "requests went alone"
echo "3. same through group_commits.py (builder=group), ok"

# 4. One or two missing pinned heads must not send the entire verified group
# through the index builder. Only their original requests go to recovery.
git --git-dir="$fixture/origin.git" update-ref refs/heads/main "$(git -C "$fixture/seed" rev-parse main)"
EXTRA_ENV="GITHUB_WORKSPACE=$fixture" run tamper
grep -h 'group commit:' "$fixture"/work_*/gm.log | grep -Eq "group commit: ($((N-2))|$((N-1))) merges in one push.*builder=group" \
  || fail "unavailable heads discarded the verified group"
[[ $(git --git-dir="$fixture/origin.git" show main:proofs/base.lean) == base ]] || fail "moved head landed"
for pr in $(seq 11 $((10 + N))); do
  on_main proofs/p$pr.lean || fail "missing p$pr after recovery"
  commit=$(git --git-dir="$fixture/origin.git" log --first-parent -1 --format=%H main -- "proofs/p$pr.lean")
  [[ $(git --git-dir="$fixture/origin.git" rev-parse "$commit^2") == "$(git -C "$fixture/seed" rev-parse "pr$pr")" ]] \
    || fail "wrong pinned parent for p$pr"
done
echo "4. unavailable heads isolated, good siblings kept in verified group, ok"
echo "test_git_merge_slot_heads: ok"
