#!/usr/bin/env bash
# Exercise fetch_group without a remote. Only a mixed request can be narrowed.
set -euo pipefail
cd "$(dirname "$0")/.."
source <(sed -n '/^gm_tick() {/,/^}/p; /^gm_count() {/,/^}/p; /^read_build_request() {/,/^}/p; /^fetch_group() {/,/^}/p' tools/git_merge.sh)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
Q=$PWD G=fixture FETCH_TIMEOUT=90 transfer_note=
mkdir req
REQS=(1)
printf '1\t%040d\tfile\tnew\t%s\teA==\t-\n' 1 "$$" > req/1
fixture() {
  case "$1" in
    cat-file) [[ $have == yes ]] ;;
    rev-parse) echo main-tip ;;
    *) return 1 ;;
  esac
}
fetch_small_group() { return 1; }
fetch_missing_from_slots() { echo recovery >> calls; }
timeout() {
  echo "${!#}" >> calls
  if [[ $fail == always || ${!#} == refs/pull/* ]]; then return 124; fi
}
main=+refs/heads/main:refs/oma/main
have=yes fail=always
if fetch_group; then exit 1; fi
[[ $(<calls) == "$main" ]]
have=no fail=mixed
: > calls
fetch_group
[[ $(<calls) == $'refs/pull/1/head\n'"$main"$'\nrecovery' && $MAIN == main-tip ]]
have=yes
: > calls
fetch_group
[[ $(<calls) == "$main" && $MAIN == main-tip ]]
echo 'group main retry passed'
