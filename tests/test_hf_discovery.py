"""Only extend the oldest-first prefix when an exact priority remains."""
from collections import defaultdict
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import hf_discovery as hd

NOW = hd.batch_routes.EXPIRES - 10
BASE = [f'{n} {n:040x} {n+1:040x}\n'.encode() for n in range(1, 401)]
BY_SHARD = defaultdict(list)
for row in hd.INDEX.read_text().splitlines():
    p, h, owner = row.split()
    BY_SHARD[int(owner)].append(f'{p} {h} {int(p):040x}\n'.encode())
BUSIEST = max(BY_SHARD, key=lambda x: len(BY_SHARD[x]))
MORE = BY_SHARD[BUSIEST]


class Discovery(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.window = self.root / 'new.txt'
        self.window.write_bytes(b''.join(BASE + MORE))

    def test_owner_limit(self):
        everything = sorted((r for rows in BY_SHARD.values() for r in rows),
                            key=lambda line: int(line.split()[0]))
        self.window.write_bytes(b''.join(BASE + everything))
        self.assertEqual(len(everything), 1969)
        self.assertEqual(len(BY_SHARD), 64)
        for shard in range(64):
            last = everything.index(BY_SHARD[shard][-1])
            expected = everything[:min(48, last + 1)]
            self.assertEqual(hd.extra(self.window, shard, NOW), b''.join(expected))
        self.assertFalse(hd.extra(self.window, 64, NOW))

    def test_no_skipping(self):
        neutral = [f'{n} {n:040x} {n+1:040x}\n'.encode() for n in range(401, 451)]
        self.window.write_bytes(b''.join(BASE + neutral))
        self.assertFalse(hd.extra(self.window, BUSIEST, NOW))
        self.window.write_bytes(b''.join(BASE + neutral + MORE))
        self.assertEqual(self.describe(), (b'1', BASE + neutral[:48]))
        late = b'900000 ' + b'a'*40 + b' ' + b'b'*40 + b'\n'
        self.window.write_bytes(b''.join(BASE + neutral[:3] + MORE[:2] + [late]))
        self.assertEqual(hd.extra(self.window, BUSIEST, NOW), b''.join(neutral[:3] + MORE[:2]))
        self.assertFalse(hd.extra(self.window, (BUSIEST + 1) % 64, NOW))

    def test_exact_fallback(self):
        self.assertFalse(hd.extra(self.window, BUSIEST, NOW + 10))
        with patch.object(hd, 'INDEX', self.window):
            self.assertFalse(hd.extra(self.window, BUSIEST, NOW))
        with patch.object(hd.batch_routes, 'DIGEST', '0' * 64):
            self.assertFalse(hd.extra(self.window, BUSIEST, NOW))
        for suffix in [MORE[0], b'bad\n', MORE[-1].rstrip()]:
            self.window.write_bytes(b''.join(BASE + MORE) + suffix)
            self.assertFalse(hd.extra(self.window, BUSIEST, NOW))
        p, h, m = MORE[0].split()
        for row in [p + b' ' + b'f'*40 + b' ' + m + b'\n', p + b' ' + h + b' ' + h + b'\n']:
            self.window.write_bytes(b''.join(BASE + [row]))
            self.assertFalse(hd.extra(self.window, BUSIEST, NOW))
        self.window.write_bytes(b''.join(BASE[:-1] + MORE[:1]))
        self.assertFalse(hd.extra(self.window, BUSIEST, NOW))

    def describe(self, command="worker", **options):
        script = (ROOT / 'tools/batch_check.sh').read_text().split('case "$CMD" in', 1)[0]
        # Run the actual shell functions with a frozen clock for this expiring index.
        script += """
python3() {
    shift
    command python3 -IB -c 'import runpy,sys,time; time.time=lambda n=int(sys.argv[1]): n; sys.argv=sys.argv[2:]; runpy.run_path(sys.argv[0],run_name="__main__")' "$NOW" "$@"
}
describe_window
echo "$DESCRIBE_EXTRA"
"""
        env = dict(PATH=os.environ['PATH'], BC=str(self.root), WS=str(ROOT),
                   SHARD=str(BUSIEST), SHARDS='64', NOW=str(NOW))
        env.update(options)
        result = subprocess.check_output(['bash', '-c', script, 'test', command], env=env)
        return result.splitlines()[-1], self.window.read_bytes().splitlines(keepends=True)

    def test_real_window(self):
        flag, rows = self.describe()
        self.assertEqual(flag, b'1')
        self.assertEqual(rows, BASE + MORE[:48])
        self.window.write_bytes(b''.join(BASE + MORE))
        flag, rows = self.describe()
        self.assertEqual(flag, b'0')
        self.assertEqual(rows, MORE)

    def test_staged_metadata(self):
        script = (ROOT / 'tools/batch_check.sh').read_text().split('case "$CMD" in', 1)[0]
        script += "\ncommit_descriptions\n"
        env = dict(PATH=os.environ['PATH'], BC=str(self.root), WS=str(ROOT))
        refs = BASE + MORE[:48]
        (self.root / 'expanded-refs.txt').write_bytes(b''.join(refs))
        rows = []
        for line in refs:
            p, h, m = line.split()
            rows.append(m + b'\t' + h + b'\t1000\t1\tproofs/' + p + b'.lean\t1\n')
        def commit(values):
            meta = self.root / 'meta.tsv'
            meta.write_bytes(b'')
            (self.root / 'expanded-meta.tsv').write_bytes(b''.join(values))
            subprocess.check_call(['bash', '-c', script, 'test', 'worker'], env=env)
            return meta.read_bytes().splitlines(keepends=True)
        self.assertEqual(commit(rows), rows)
        self.assertEqual(commit(rows[1:]), rows[1:400])
        self.assertEqual(commit(rows[:-1]), rows[:400])
        self.assertEqual(commit(rows[:-1] + [rows[-1].rstrip()]), rows[:400])
        self.assertEqual(commit(rows[:-1] + [rows[-2]]), rows[:400])
        self.assertEqual(commit(rows[:-1] + [rows[-1].replace(b'1000', b'x')]), rows[:400])
        self.assertEqual(commit(rows[:-1] + [rows[-1].replace(b'\t1\t', b'\t0\t')]), rows[:400])
        self.assertEqual(commit(rows[:-1] + [rows[-1].replace(refs[-1].split()[1], b'f'*40)]), rows[:400])

    def test_fetch_chunks(self):
        script = (ROOT / 'tools/batch_check.sh').read_text().split('case "$CMD" in', 1)[0]
        script += """
DESCRIBE_EXTRA=$EXPANDED
BATCH_DEADLINE=1
HEAD_DEADLINE=0
past_deadline() { return 1; }
cut_secs() { echo 120; }
if ! type mapfile >/dev/null 2>&1; then
    set +u  # Bash 3 treats empty arrays as unbound
    mapfile() { refs=(); while IFS= read -r row; do refs+=("$row"); done; }
fi
git() { return 1; }
python3() { return 0; }
timeout() {
    local count=0 arg
    for arg in "$@"; do [[ $arg != +* ]] || count=$((count + 1)); done
    echo "$count"
}
fetch_heads "$BC/missing.txt"
probe_merges "$BC/missing.txt" main
fetch_batch_refs
"""
        (self.root / 'merges.git').mkdir()
        (self.root / 'missing.txt').write_bytes(b''.join(BASE + MORE[:48]))
        env = dict(PATH=os.environ['PATH'], BC=str(self.root), WS=str(ROOT))
        for mode, counts in [('1', [448] * 3), ('0', [400, 48] * 3)]:
            proc = subprocess.check_output(['bash', '-c', script, 'test', 'worker'],
                                           env=dict(env, EXPANDED=mode))
            self.assertEqual(list(map(int, proc.split())), counts)

    def test_holds_and_expiry(self):
        p, h, _ = MORE[-1].decode().split()
        hold = f'|{p}@{h}|'
        for config in [dict(command='discover'), dict(BATCH_HF_MODE='observe'), dict(BATCH_HF_HOLD=hold),
                       dict(BATCH_HF_MODE='reuse'), dict(SHARDS='32'), dict(NOW=str(NOW + 10))]:
            (self.root / 'describe_tried.txt').write_bytes(b'')
            self.window.write_bytes(b''.join(BASE + MORE))
            self.assertEqual(self.describe(**config), (b'0', BASE))
        (self.root / 'describe_tried.txt').write_bytes(b'')
        self.window.write_bytes(b''.join(BASE + MORE))
        result = self.describe(BATCH_HF_MODE='reuse', BATCH_HF_HOLD=hold,
                               BATCH_HF_LOCAL_HOLD=hold, BATCH_HF_INDEX_SHA256='f'*64)
        self.assertEqual(result, (b'0', BASE + MORE[-1:]))


if __name__ == '__main__':
    unittest.main()
