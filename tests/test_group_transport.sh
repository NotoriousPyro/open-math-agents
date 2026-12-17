#!/usr/bin/env bash
# File-only tests of the writer's actual helpers. Never run its queue entrypoint.
set -euo pipefail
writer=$(cd "$(dirname "$0")/.." && pwd)/tools/git_merge.sh
fixture=$(mktemp -d)
trap 'rm -rf -- "$fixture"' EXIT
export GIT_ALLOW_PROTOCOL=file GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export GIT_AUTHOR_NAME=test GIT_AUTHOR_EMAIL=t@example.test GIT_COMMITTER_NAME=test GIT_COMMITTER_EMAIL=t@example.test
cd "$fixture"
export GITHUB_WORKSPACE=$PWD
GITHUB_WORKSPACE=$(pwd -P)
Q=$GITHUB_WORKSPACE/spool
mkdir -p base/.github work_1 "$Q/req" "$Q/res"
control=$GITHUB_WORKSPACE/base/.github/merger-group-build
echo 'use 56 2099999999' > "$control"
cd work_1
git init -q -b main base
G='git -C base'
MYREPO=$($G rev-parse --absolute-git-dir)
source <(sed -n '
  /^group_builder_enabled() {/,/^}/p
  /^slot_pin_matches() {/,/^}/p
  /^fetch_slot_batch() (/,/^)/p
  /^confirm_paced_refs() {/,/^}/p
  /^read_group() {/,/^}/p
  /^prefetch_growth_slots() {/,/^}/p
  /^prefetch_paced_batch() {/,/^}/p' "$writer")

# The local origin advertises a changed head for request 2, even though its
# original commit is pinned and available in the private worker.
origin=$GITHUB_WORKSPACE/origin.git
git init --bare -q "$origin"
$G remote add origin "file://$origin"
for i in {1..9}; do
  src=$GITHUB_WORKSPACE/base_$i/.git
  git init --bare -q "$src"
  tree=$(git -C "$src" mktree </dev/null)
  heads[i]=$(git -C "$src" commit-tree "$tree" -m "trial $i")
  git -C "$src" update-ref "refs/oma/req/$i" "${heads[i]}"
  git -C "$origin" fetch -q "file://$src" "refs/oma/req/$i:refs/pull/$i/head"
  printf '%s\t%s\tfile\tadd\t%s\tnote\t%s\n' "$i" "${heads[i]}" "$$" "$src" > "$Q/req/$i"
done
git -C "$origin" update-ref refs/heads/main "${heads[1]}"
git -C "$origin" update-ref refs/pull/2/head "${heads[1]}"
MAXCHAIN=56 OMA_WRITER_SPACING=1 MERGER_EARLY_MIN_GROUP=36
filtered_group_enabled() { return 1; }
prepare_paced_prefix() { echo "${#REQS[@]}" >> prepared; }
fetch_paced_refs() { echo "${2:-paced} ${group_refs[*]}" >> fetched; }
timeout() { echo "$*" >> local_fetch; command timeout "$@"; }
wave() {
  local -a REQS=(1) group_refs=(refs/heads/main refs/pull/1/head)
  : > fetched; : > prepared; : > local_fetch
  prefetch_paced_batch "$(( $(date +%s) + $1 ))"
  [[ $(cat prepared) == $'1\n9' ]]
  [[ $(head -1 fetched) == 'paced refs/heads/main refs/pull/1/head' ]]
}
remote_growth() {
  wave "$1"
  [[ $(wc -l < fetched) -eq 2 ]]
  [[ $(tail -1 fetched) == "paced-growth $(echo refs/pull/{2..9}/head)" ]]
}
wave 60
[[ $(wc -l < fetched) -eq 1 && $(cat local_fetch) == *'fetch.unpackLimit=8'* ]]
for i in {2..9}; do $G --no-lazy-fetch cat-file -e "${heads[i]}^{commit}"; done
[[ ! -e $MYREPO/objects/info/alternates && -z $($G show-ref || :) ]]
[[ ! -e "$Q/res/2" && -e "$Q/req/2" ]]
python3() { return 1; }  # Require the real ls-remote fallback.
finish_group() { echo "$*" > deferred; }
read_group snapshot
confirm_paced_refs
[[ $MAIN == "${heads[1]}" && ${REQS[*]} == '1 3 4 5 6 7 8 9' && $(cat deferred) == 'DEFER 2' ]]
$G config pack.window 3
wave 60
[[ -s local_fetch && $(cat local_fetch) != *'fetch.unpackLimit'* ]]
$G config --unset pack.window
remote_growth 20
[[ ! -s local_fetch ]]
( timeout() { return 124; }; remote_growth 60 )
( OMA_WRITER_SPACING=0; remote_growth 60; [[ ! -s local_fetch ]] )
echo 'use 56 1000000000' > "$control"
remote_growth 60
[[ ! -s local_fetch ]]
echo 'use 56 2099999999' > "$control"
git -C "$GITHUB_WORKSPACE/base_9/.git" update-ref -d refs/oma/req/9
remote_growth 60
[[ ! -s local_fetch ]]

# Select push options without invoking the transport.
awk '/^        local -a pack_opts=/{copy=1} /^        if OUT=.*OMA_ORDINARY_GROUP_TURN=1 writer_transport/{exit} copy' "$writer" > options
nproc() { echo "${cpus:-4}"; }
options() {
  local -a REQS=() push_context=()
  local ordinary_turn=${ordinary:-1} complete_objects=${retry:-0} TIP i
  : > gm_results
  for (( i=1; i<=$1; i++ )); do
    REQS+=("r$i")
    printf -v TIP '%040x' "$i"
    printf 'r%s\tOK\t%s\n' "$i" "$TIP" >> gm_results
  done
  if [[ ${partial:-0} == 1 ]]; then echo partial >> gm_results; fi
  source ./options
  [[ ${pack_opts[*]} == "$2" ]]
}
options 10 ''
options 11 '-c pack.threads=1 -c pack.window=2'
options 17 '-c pack.threads=1 -c pack.window=2'
options 36 '-c pack.threads=1 -c pack.window=1'
cpus=2 options 36 ''
ordinary=0 options 36 ''
retry=1 options 36 ''
partial=1 options 36 ''
$G config pack.threads 3
options 36 ''
# A live main-only read can use the dispatcher's checkout. Keep the origin
# local and record every network fallback, including stale and busy cases.
(
  source <(sed -n '
    /^gm_tick() {/,/^}/p
    /^gm_count() {/,/^}/p
    /^copy_confirmed_main() (/,/^)/p
    /^read_build_request() {/,/^}/p
    /^fetch_group() {/,/^}/p' "$writer")
  mkdir main-only
  cd main-only
  export GITHUB_WORKSPACE=$PWD OMA_GM_TICKS=$PWD/ticks
  unset MERGER_LOCAL_MAIN
  touch base.lock
  git init -q -b main base
  git -C base commit --allow-empty -qm common
  git clone -q --no-local base worker
  echo fresh > base/file
  git -C base add file
  git -C base commit -qm fresh
  current=$(git -C base rev-parse HEAD)
  git clone -q --bare base origin.git
  git -C base commit --allow-empty -qm ahead
  next=$(git -C base rev-parse HEAD)
  git -C origin.git fetch -q ../base "$next:refs/heads/main"
  Q=$PWD REQS=(1) transfer_note= FETCH_TIMEOUT=5
  mkdir req
  printf '1\t%s\tfile\tnew\t%s\tdGVzdA==\t-\n' "$(git -C worker rev-parse HEAD)" "$$" > req/1
  group_builder_enabled() { return 1; }
  fetch_small_group() { return 1; }
  timeout() {
    case "$*" in
      *" origin "*) echo origin >> calls ;;
      *file://*) [[ $expected != failed ]] || return 124 ;;
    esac
    command timeout "$@"
  }
  # Each trial starts with a fresh worker missing the requested commit.
  trial() (
    local expected=$1 live=$2 source=$3 calls=$4
    git -C base checkout -q --detach "$source"
    mkdir "$expected"
    cp -r worker "$expected/base"
    cd "$expected"
    if [[ $expected == nocommon ]]; then
      $G checkout -q --orphan unrelated
      $G commit --allow-empty -qm unrelated
    fi
    $G remote set-url origin "file://$GITHUB_WORKSPACE/origin.git"
    echo keep > base/.git/FETCH_HEAD
    : > "$OMA_GM_TICKS"
    : > calls
    fetch_group "$live"
    [[ $(wc -l < calls) == "$calls" ]]
    [[ $($G show "$MAIN:file") == fresh ]]
    if [[ $expected == hit ]]; then
      [[ $MAIN == "$current" && $(cat base/.git/FETCH_HEAD) == keep ]]
    else
      [[ $MAIN == "$next" ]]
    fi
    if [[ $expected == unverified ]]; then
      if grep -q gmmaincopy "$OMA_GM_TICKS"; then exit 1; fi
    else grep -qx "#gmmaincopy $expected" "$OMA_GM_TICKS"; fi
  )
  trial hit "$current" "$current" 0
  trial failed "$next" "$next" 1
  trial miss "$next" "$current" 1
  trial nocommon "$next" "$next" 1
  ( exec 9>base.lock; flock 9; trial busy "$next" "$next" 1 )
  MERGER_LOCAL_MAIN=0 trial off "$next" "$next" 1
  trial unverified "" "$next" 1
)
(
  source <(sed -n '
    /^gm_count() {/,/^}/p
    /^gm_tick() {/,/^}/p
    /^cache_published_main() (/,/^)/p
    /^release_main_lock() {/,/^}/p
    /^finish_single_push() {/,/^}/p
    /^copy_confirmed_main() (/,/^)/p' "$writer")
  mkdir postpush
  cd postpush
  export GITHUB_WORKSPACE=$PWD OMA_GM_TICKS=$PWD/ticks
  unset MERGER_LOCAL_MAIN
  touch base.lock
  git init -q -b main base
  git -C base commit --allow-empty -qm seed
  seed=$(git -C base rev-parse HEAD)
  git clone -q --bare base origin.git
  git clone -q --no-local origin.git base_1
  git clone -q --no-local origin.git base_2
  mkdir work_1 work_2
  ln -s ../base_1 work_1/base
  ln -s ../base_2 work_2/base
  echo keep > base/.git/FETCH_HEAD
  echo keep > base_refreshed_at
  cd work_1
  echo landed > base/file
  $G add file
  tree=$($G write-tree)
  first=$($G commit-tree "$tree" -p "$seed" -m first)
  skipped=$($G commit-tree "$tree" -p "$first" -m skipped)
  last=$($G commit-tree "$tree" -p "$skipped" -m last)
  exec 8>../writer.lock
  timeout() {
    flock -n ../writer.lock true || return 1
    [[ ${simulate_failure:-0} == 0 ]] || return 124
    command timeout "$@"
  }
  store() {
    flock 8
    release_main_lock "$1" "$2"
    tail -1 ../ticks | grep -qx "#gmmainstore $3"
  }
  $G push -q origin "$first:refs/heads/main"
  MERGER_LOCAL_MAIN=0 store "$seed" "$first" off
  ( exec 9<../base.lock; flock -s 9; store "$seed" "$first" busy )
  simulate_failure=1 store "$seed" "$first" failed
  if git -C ../base cat-file -e "$first^{commit}" 2>/dev/null; then exit 1; fi
  store "$seed" "$first" stored
  # A busy refresh skips one update. The following writer must be able
  # to negotiate from its seed without waiting for a dispatcher refresh.
  $G push -q origin "$skipped:refs/heads/main"
  ( exec 9<../base.lock; flock -s 9; store "$first" "$skipped" busy )
  if git -C ../base cat-file -e "$skipped^{commit}" 2>/dev/null; then exit 1; fi
  $G push -q origin "$last:refs/heads/main"
  flock 8
  [[ $(finish_single_push "$skipped" "$last") == "$last" ]]
  tail -1 ../ticks | grep -qx '#gmmainstore stored'
  # A delayed earlier writer cannot replace the newer entry.
  release_main_lock "$seed" "$first"
  cd ../work_2
  copy_confirmed_main "$last"
  grep -qx '#gmmainsrc recent' ../ticks
  [[ $($G show "$last:file") == landed && $($G rev-parse HEAD) == "$seed" ]]
  [[ $(git -C ../base rev-parse HEAD) == "$seed" && ! -e ../base/file ]]
  [[ $(cat ../base/.git/FETCH_HEAD) == keep && $(cat ../base_refreshed_at) == keep ]]
  git -C ../base diff --quiet HEAD
)
echo 'group transport passed'
