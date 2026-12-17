#!/usr/bin/env bash
# Exercise a slot with a clean index, then invalidate each reuse condition.
set -euo pipefail
cd "$(dirname "$0")/.."
eval "$(sed -n '/^lint_inputs_ready() (/,/^)/p' tools/verdict_one.sh)"
grep -q 'if lint_inputs_ready "$lint_main"' tools/verdict_one.sh
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
git init -q base
g() { git -C base "$@"; }
for dir in statements reductions data content/proposals proofs; do
  mkdir -p "base/$dir"
  echo original > "base/$dir/a"
done
g add .
g -c user.name=test -c user.email=test@example.invalid commit -qm initial
rev=$(g rev-parse HEAD)
miss() {
  if lint_inputs_ready "$1" 2>/dev/null; then echo "unexpected hit: $2" >&2; exit 1; fi
}
lint_inputs_ready "$rev"
echo unrelated > base/proofs/a
lint_inputs_ready "$rev"
echo changed > base/data/a
miss "$rev" modified
g add data/a
miss "$rev" staged
g checkout -q "$rev" -- data
rm base/reductions/a
miss "$rev" missing
g checkout -q "$rev" -- reductions
touch base/content/proposals/extra
miss "$rev" untracked
rm base/content/proposals/extra
g update-index --assume-unchanged statements/a
echo changed > base/statements/a
miss "$rev" hidden
g update-index --no-assume-unchanged statements/a
g checkout -q "$rev" -- statements
g update-index --skip-worktree data/a
miss "$rev" sparse
g update-index --no-skip-worktree data/a
touch base/.git/index.lock
miss "$rev" locked
rm base/.git/index.lock
miss 0000000000000000000000000000000000000000 invalid
lint_inputs_ready "$rev"
g rm -q content/proposals/a
g -c user.name=test -c user.email=test@example.invalid commit -qm removed
miss HEAD no-proposals
miss "$rev" old-revision
echo 'lint input reuse passed'
