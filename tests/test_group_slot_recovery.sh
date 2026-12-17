#!/usr/bin/env bash
# One local pack for pinned requests after a failed remote group fetch.
set -euo pipefail
cd "$(dirname "$0")/.."
source <(sed -n '
  /^gm_tick() {/,/^}/p
  /^gm_count() {/,/^}/p
  /^read_build_request() {/,/^}/p; /^fetch_group() {/,/^}/p
  /^fetch_missing_from_slots() {/,/^}/p
  /^group_builder_enabled() {/,/^}/p
  /^slot_pin_matches() {/,/^}/p
  /^fetch_slot_batch() (/,/^)/p' tools/git_merge.sh)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_ALLOW_PROTOCOL=file
export GIT_AUTHOR_NAME=test GIT_AUTHOR_EMAIL=test@example.org GIT_COMMITTER_NAME=test GIT_COMMITTER_EMAIL=test@example.org
GITHUB_WORKSPACE=$(pwd -P)
Q=$GITHUB_WORKSPACE/q
mkdir -p base/.github "$Q/req" work_1
echo 'use 56 4102444800' > base/.github/merger-group-build
REQS=(1 2 3 4)
for i in "${REQS[@]}"; do
  dir=$GITHUB_WORKSPACE/base_$((i+1))
  git init -q "$dir"
  git -C "$dir" commit --allow-empty -qm "head $i"
  head[$i]=$(git -C "$dir" rev-parse HEAD)
  git -C "$dir" update-ref "refs/oma/req/$i" "${head[$i]}"
  printf '%s\t%s\tfile\tnew\t%s\teA==\t%s\n' "$i" "${head[$i]}" "$$" "$dir/.git" > "$Q/req/$i"
done
cd work_1
timeout() {
  case "$*" in
    *gm-objects.*) echo pool >> calls; [[ $simulate != error && $simulate != prior ]] || return 1 ;;
    *" origin "*) echo remote >> calls; return 1 ;;
    *file://*) echo single >> calls ;;
  esac
  command timeout "$@"
}
trial() {
  local simulate=$1 expected=$2
  git init -q "$simulate"
  G="git -C $simulate"
  MYREPO=$PWD/$simulate/.git
  : > calls
  fetch_missing_from_slots 0
  [[ $(<calls) == "$expected" ]]
  for i in 1 2 3; do $G cat-file -e "${head[$i]}^{commit}"; done
}
trial clean pool
trial error $'pool\nsingle\nsingle\nsingle\nsingle'
# A failed initial pool and remote fetch must go straight to serial recovery.
(
  simulate=prior FETCH_TIMEOUT=5 transfer_note= OMA_GM_TICKS=$PWD/ticks
  git init -q prior
  G="git -C prior"
  MYREPO=$PWD/prior/.git
  $G commit --allow-empty -qm main
  : > calls
  fetch_group "$($G rev-parse HEAD)"
  [[ $(<calls) == $'pool\nremote\nsingle\nsingle\nsingle\nsingle' ]]
  grep -q '^gmslotsdone ' ticks
  for i in "${REQS[@]}"; do $G cat-file -e "${head[$i]}^{commit}"; done
)
# A changed pin cannot substitute for the original fourth head.
git -C ../base_5 commit --allow-empty -qm changed
git -C ../base_5 update-ref refs/oma/req/4 HEAD
trial moved $'pool\nsingle'
if $G cat-file -e "${head[4]}^{commit}" 2>/dev/null; then exit 1; fi
echo 'slot recovery passed'
