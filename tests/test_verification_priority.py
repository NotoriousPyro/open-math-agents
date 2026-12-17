"""Scheduling hints cannot create jobs or modify verdicts."""
import collections
import hashlib
import itertools
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest

TOOLS = Path(__file__).resolve().parents[1] / "tools"
MODULE = TOOLS / "batch_routes.py"
api = runpy.run_path(str(MODULE))
ORDER = api["ordered"]
EXPIRES = api["EXPIRES"]
PINNED = sorted(api["hints"](EXPIRES - 1))


class Hints(unittest.TestCase):
    def test_expiry_tamper(self):
        self.assertEqual(len(PINNED), 2251)
        lines = (TOOLS.parent / "data" / "verification_priority.txt").read_bytes().splitlines(keepends=True)
        self.assertEqual(len(lines), len(PINNED))
        self.assertEqual(hashlib.sha256(b"".join(lines[:716])).hexdigest(),
                         "57024ee4049e256b1f2d46f1bd042dbe703ae65d73e7e316b9cf45f2e3210a3b")
        self.assertFalse(api["hints"](EXPIRES))
        with tempfile.TemporaryDirectory() as tmp:
            module = Path(tmp) / "tools" / MODULE.name
            module.parent.mkdir()
            (Path(tmp) / 'data').mkdir()
            module.write_bytes(MODULE.read_bytes())
            (Path(tmp) / 'data' / 'verification_priority.txt').write_text("1 " + "1" * 40 + "\n")
            self.assertFalse(runpy.run_path(str(module))["hints"](EXPIRES - 1))

    def test_exact_eligible_only(self):
        number, sha = PINNED[0]
        row = (1, int(number), sha, "merge")
        default = (3, 5, "a" * 40, "other")
        def select(item=row, skip=False, hold="", now=EXPIRES - 1):
            return api["prefer"](default, [item, default], lambda r: skip, now, hold)
        self.assertEqual(select(), row)
        self.assertEqual(select((1, int(number), "0"*40, "other")), default)
        self.assertEqual(select(skip=True), default)
        self.assertEqual(select(hold=f"|{number}@{sha}|"), default)
        self.assertEqual(select(now=EXPIRES), default)

    def test_preserve_order_and_multiplicity(self):
        rows = [f"{i} u{i} 0\n".encode() for i in range(1, 13)]
        heads = [f"{i:040x}\trefs/pull/{i}/head" for i in range(1, 13)]
        wanted = {("8", f"{8:040x}"), ("10", f"{10:040x}")}
        promoted = ORDER(rows, heads, 0, 1, 0, 0, wanted)
        self.assertEqual(promoted[:3], [rows[0], rows[7], rows[1]])
        self.assertEqual(ORDER(rows, [], 0, 1, 0, 0, wanted), rows)
        self.assertEqual(ORDER(rows, heads + heads, 0, 1, 0, 0, wanted), rows)
        self.assertEqual(ORDER(rows, heads, 0, 2, 0, 1, wanted), rows)
        for broken in (heads[1:], heads + ["unk"]):
            self.assertEqual(ORDER(rows, broken, 0, 1, 0, 0, wanted), rows)
        same = rows.copy()
        same[7] = b"8 U3 0\n"
        self.assertEqual(ORDER(same, heads, 0, 1, 0, 0, {("8", f"{8:040x}")}), same)
        self.assertEqual(ORDER(same, heads, 0, 2, 0, 0, {("8", f"{8:040x}")}), same)
        for mask in itertools.product((0, 1), repeat=6):
            hints = {(str(i), f"{i:040x}") for i, flag in enumerate(mask, 6) if flag}
            for offset in (0, 3):
                for sweep in (0, 1):
                    for shard in range(3):
                        ranked = ORDER(rows, heads, offset, 3, shard, sweep, hints)
                        self.assertEqual(collections.Counter(ranked), collections.Counter(rows))
                        self.assertEqual(ranked[:offset], rows[:offset])
                        for i, elem in enumerate(rows):
                            if (i + 1) % (3 - sweep) != shard - sweep:
                                self.assertEqual(ranked[i], elem)

    def test_cli(self):
        number, sha = PINNED[0]
        with tempfile.TemporaryDirectory() as tmp:
            src, heads = Path(tmp) / 'order', Path(tmp) / 'heads'
            src.write_text(f"1 a 0\n2 b 0\n{number} c 0\n")
            heads.write_text(f"{'a'*40} refs/pull/1/head\n{'b'*40} refs/pull/2/head\n{sha} refs/pull/{number}/head\n")
            def invoke():
                return subprocess.check_output(
                    [sys.executable, "-IB", "-c",
                     "import time,runpy,sys; time.time=lambda: " + str(EXPIRES - 10) +
                     "; sys.argv=sys.argv[1:]; runpy.run_path(sys.argv[0],run_name='__main__')",
                     str(MODULE), "priority", str(src), str(heads), "0", "1", "0", "0"])
            self.assertEqual(invoke().decode(), f"1 a 0\n{number} c 0\n2 b 0\n")
            heads.write_text(heads.read_text().split("\n", 1)[1])
            self.assertEqual(invoke(), src.read_bytes())

    def test_real_picker(self):
        script = (TOOLS / "batch_check.sh").read_text()
        body = script.split('pick() {  # $1 pick counter', 1)[1].split("<<'PY'\n", 1)[1].split("\nPY\n", 1)[0]
        body = body.replace("now = int(time.time())", f"now = {EXPIRES - 10}")
        number, sha = PINNED[0]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("running.txt", "done.tsv", "rej.tsv"):
                (root / name).touch()
            h = 'c' * 40
            (root / 'open.txt').write_text(f"1 {h} m1\n{number} {sha} m2\n")
            meta = f"m1\t{h}\t10\t1\tproofs/a.lean\t1\nm2\t{sha}\t2\t1\tproofs/b.lean\t1\n"
            (root / 'meta.tsv').write_text(meta)
            def pick(n):
                return subprocess.check_output(
                    [sys.executable, "-IB", "-c", body, tmp, "0", "1", str(n), ""],
                    env={"WS": str(TOOLS.parent), "BATCH_CENSUS": tmp}, text=True).split()[0]
            self.assertEqual(pick(0), "1")
            self.assertEqual(pick(2), "1")
            self.assertEqual(pick(1), number)
            green = root / 'green-queue.tsv'
            green.write_text(f"{EXPIRES - 20}\n{number} {sha}\n")
            self.assertEqual(pick(1), "1")
            green.unlink()
            (root / 'meta.tsv').write_text(meta.replace('b.lean', 'a.lean'))
            self.assertEqual(pick(1), "1")
            (root / 'meta.tsv').write_text(meta)
            for file, value in (("deferred.tsv", f"{number}\t{sha}\n"),
                                ("running.txt", f"{number}\n"),
                                ("reviewed.tsv", f"{number}\t{sha}\n")):
                (root / file).write_text(value)
                self.assertEqual(pick(1), "1")
                (root / file).write_text("")


if __name__ == "__main__":
    unittest.main()
