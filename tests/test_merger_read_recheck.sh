#!/usr/bin/env bash
# Test the real read decision with a shared failure history, without a remote.
set -euo pipefail
cd "$(dirname "$0")/.."
eval "$(sed -n '/^git_read_note() {/,/^}/p; /^git_reads_paused() {/,/^}/p; /^merge_ref_allowed() {/,/^}/p' tools/verdict_one.sh)"
grep -q '^elif (( ! GIT_READS_PAUSED )) && merge_ref_allowed &&' tools/verdict_one.sh
GITHUB_WORKSPACE=$(mktemp -d)
trap 'rm -rf "$GITHUB_WORKSPACE"' EXIT
cd "$GITHUB_WORKSPACE"
mkdir -p base/.github
echo auto > base/.github/merger-git-reads
OMA_GITREAD_FILE=$PWD/reads
PR=17 GIT_READS_PAUSED=0 HEAD_FETCH_FAILED=0 GIT_READ_ROLE=
tick() { echo "$1" >> ticks; }
echo 'transport timeout' > head_fetch.err
git_read_note F
git_read_note F
if git_reads_paused; then exit 1; fi
HEAD_FETCH_FAILED=1
merge_ref_allowed
git_read_note F head_fetch.err
if merge_ref_allowed; then exit 1; fi
[[ $GIT_READS_PAUSED == 1 && ! -e reads.probe ]]
grep -qx gitreadreskip ticks

# The next new review still gets its probe. No in-flight probe is suppressed.
GIT_READS_PAUSED=0
if git_reads_paused; then exit 1; fi
[[ $GIT_READ_ROLE == probe && -e reads.probe ]]
merge_ref_allowed
GIT_READ_ROLE=
git_reads_paused
PR=20
if git_reads_paused; then exit 1; fi
[[ $GIT_READ_ROLE == control ]]
merge_ref_allowed

PR=17 GIT_READ_ROLE=
echo "fatal: couldn't find remote ref refs/pull/17/head" > head_fetch.err
merge_ref_allowed
: > head_fetch.err
HEAD_FETCH_FAILED=0
merge_ref_allowed
HEAD_FETCH_FAILED=1
echo off > base/.github/merger-git-reads
merge_ref_allowed
echo auto > base/.github/merger-git-reads
git_read_note S
merge_ref_allowed
[[ $GIT_READS_PAUSED == 0 ]]
echo 'merge-ref recheck passed'
