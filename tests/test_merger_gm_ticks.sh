#!/usr/bin/env bash
# Merge-step timings (17 Dec): tools/git_merge.sh writes gm_tick/gm_count lines to $OMA_GM_TICKS and
# tools/verdict_one.sh adds them to the run's Tphases (gm_ticks_merge, also from its EXIT trap). Measurement only.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
cd "$W"
# the two writers, as defined in git_merge.sh
eval "$(sed -n '/^gm_tick() {/,/^}/p;/^gm_count() {/,/^}/p' "$ROOT/tools/git_merge.sh")"
declare -F gm_tick >/dev/null && declare -F gm_count >/dev/null
# unset: no file, no error
unset OMA_GM_TICKS; gm_tick gmqueued; gm_count gmres OK; [[ ! -e gm_ticks ]]
# unwritable: no error, nothing on stderr
OMA_GM_TICKS="$W/no/such/dir/gm_ticks" gm_tick gmqueued 2> err.txt; [[ ! -s err.txt ]]
export OMA_GM_TICKS="$W/gm_ticks"
EPOCHSECONDS=1797460100 gm_tick gmqueued
gm_count gmres OK          # upper case and other characters are written as [a-z0-9_]
gm_count gmleadbuilt 12
gm_count gmx 'Mixed-Case;x'
# hostile or malformed lines are dropped by the reader
printf '%s\n' 'BAD 1797460100' 'gmy notanumber' '#gmz A;b' 'gmw 1797460150 extra' >> gm_ticks
# the reader, as defined in verdict_one.sh
eval "$(sed -n '/^gm_ticks_merge() {/,/^}/p' "$ROOT/tools/verdict_one.sh")"
declare -F gm_ticks_merge >/dev/null
T0=1797460000; TL=" pr=0 premerge=90"
gm_ticks_merge
want=" pr=0 premerge=90 gmqueued=100 gmres=ok gmleadbuilt=12 gmx=mixed_case_x"
[[ $TL == "$want" ]] || { echo "unexpected TL: $TL" >&2; exit 1; }
[[ ! -e gm_ticks ]]
# the whole line survives merger_loop.sh's Tphases filter (its regex, copied from the summary line)
grep -q "grep -m1 -oE '^T\[a-z_\]+=\[0-9 a-z_=\]+'" "$ROOT/tools/merger_loop.sh"
line="Tphases=${TL# } merged=101 end=105"
[[ $(grep -m1 -oE '^T[a-z_]+=[0-9 a-z_=]+' <<< "$line") == "$line" ]] || { echo "Tphases line cut" >&2; exit 1; }
# no file: TL unchanged
gm_ticks_merge; [[ $TL == "$want" ]]
# more than 128 lines: only the first 128 are read
for i in $(seq 1 150); do echo "gmq 1797460001"; done > gm_ticks
TL=""; gm_ticks_merge; n=$(grep -o 'gmq=' <<< "$TL" | wc -l); [[ $n == 128 ]]
# a run that exits inside the merge step still prints the ticks (EXIT trap; an exit, not a signal, so the result is fixed)
cat > run.sh <<EOS
set -euo pipefail
cd "$W"
T0=1797460000; TL=" pr=0"
tick() { TL="\$TL \$1=1"; }
$(sed -n '/^gm_ticks_merge() {/,/^}/p' "$ROOT/tools/verdict_one.sh")
$(grep -m1 "^trap '.*gm_ticks_merge" "$ROOT/tools/verdict_one.sh")
printf '%s\n' 'gmqueued 1797460100' '#gmres OK' > gm_ticks
printf '%s\n' 'gmheadfetch 1797460050' >> gm_ticks
exit 1
EOS
out=$(bash run.sh 2>/dev/null || :)
[[ $out == *"Tphases=pr=0 gmqueued=100 gmheadfetch=50 end=1"* ]] || { echo "exiting run lost ticks: $out" >&2; exit 1; }
# every tick site is in place
for name in gmheadok gmheadfetch gmheadgot gmfilelock gmqueued gmlead gmleadrefs gmleadfetch gmleadpushed gmresult \
            gmrefsfetch gmrefsgot gmrefsfail gmslotfetch gmslotgot gmghfetch gmghgot gmghfail gmghmain gmslotsdone; do
  grep -q "gm_tick $name" "$ROOT/tools/git_merge.sh" || { echo "missing tick $name" >&2; exit 1; }
done
for name in gmleadreqs gmrefsheads gmleadlocal gmleadslot gmleadfile gmleadgh gmleadsmall gmleadok gmleadrule \
            gmleadalone gmleadkept gmres; do
  grep -q "gm_count $name" "$ROOT/tools/git_merge.sh" || { echo "missing count $name" >&2; exit 1; }
done
[[ $(grep -c '^        gm_ticks_merge$' "$ROOT/tools/verdict_one.sh") == 2 ]]
grep -q 'OMA_GM_TICKS="$PWD/gm_ticks"' "$ROOT/tools/verdict_one.sh"
echo "test_merger_gm_ticks: ok"
