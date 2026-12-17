#!/usr/bin/env bash
# One local pack for pinned requests after a failed remote group fetch.
set -euo pipefail
cd "$(dirname "$0")/.."
source <(sed -n '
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
  printf '%s\t%s\tfile\tnew\t1\teA==\t%s\n' "$i" "${head[$i]}" "$dir/.git" > "$Q/req/$i"
done
cd work_1
timeout() {
  case "$*" in
    *gm-objects.*) echo pool >> calls; [[ $simulate != error ]] || return 1 ;;
    *file://*) echo single >> calls ;;
  esac
  command timeout "$@"
}
trial() {
  local simulate=$1 previous=$2 expected=$3
  git init -q "$simulate"
  G="git -C $simulate"
  MYREPO=$PWD/$simulate/.git
  : > calls
  fetch_missing_from_slots "$previous"
  [[ $(<calls) == "$expected" ]]
  for i in 1 2 3; do $G cat-file -e "${head[$i]}^{commit}"; done
}
trial clean 0 pool
trial error 0 $'pool\nsingle\nsingle\nsingle\nsingle'
trial prior 1 $'single\nsingle\nsingle\nsingle'
# A changed pin cannot substitute for the original fourth head.
git -C ../base_5 commit --allow-empty -qm changed
git -C ../base_5 update-ref refs/oma/req/4 HEAD
trial moved 0 $'pool\nsingle'
if $G cat-file -e "${head[4]}^{commit}" 2>/dev/null; then exit 1; fi
echo 'slot recovery passed'
