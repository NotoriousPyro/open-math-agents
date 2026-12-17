"""Extend only the ordinary oldest-first prefix, without skipping any earlier ref."""
import hashlib
from pathlib import Path
import re
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import batch_routes

INDEX = Path(__file__).resolve().parents[1] / 'data' / 'hf_discovery.txt'
INDEX_SHA256 = 'b588749668d5a29deb1e291ea55467f95bb3091baa37546cf6bb55b581fc0986'
PRIORITY_SHA256 = '13210fe41171978cb7b11ccbfc74304e07e6634736de02d1248869b50bab5f9d'
ROW = re.compile(rb'([1-9][0-9]{0,9}) ([a-f0-9]{40}) ([a-f0-9]{40})\n')


def extra(window, shard, now):
    if not 0 <= shard < 64 or batch_routes.DIGEST != PRIORITY_SHA256:
        return b''
    priority = batch_routes.hints(now)
    if not priority:
        return b''
    index = INDEX.read_bytes()
    if hashlib.sha256(index).hexdigest() != INDEX_SHA256:
        return b''
    wanted = {}
    last = 0
    for line in index.decode('ascii').splitlines():
        number, head, owner = line.split()
        if int(number) <= last or (number, head) not in priority or not 0 <= int(owner) < 64:
            return b''
        last = int(number)
        if int(owner) == shard:
            wanted[last] = head.encode('ascii')
    prefix = []
    end = 0
    last = 0
    with window.open('rb') as refs:
        for i, line in enumerate(refs):
            match = ROW.fullmatch(line)
            if not match or int(match[1]) <= last:
                return b''
            last = int(match[1])
            if 400 <= i < 448:
                prefix.append(line)
            if i >= 400 and wanted.get(last) == match[2] and match[2] != match[3]:
                end = min(i - 399, 48)
    return b''.join(prefix[:end])


if __name__ == '__main__':
    try:
        output = extra(Path(sys.argv[1]), int(sys.argv[2]), time.time())
    except (OSError, ValueError, IndexError, AttributeError):
        sys.exit(1)
    sys.stdout.buffer.write(output)
