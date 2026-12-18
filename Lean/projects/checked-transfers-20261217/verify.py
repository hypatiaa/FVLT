"""Verify a local release. Optional fetch obtains pinned Lean imports only."""
from pathlib import Path
from hashlib import sha256
from urllib.request import urlopen
import sys

root = Path(__file__).resolve().parent

def verify(data, digest, name):
    if sha256(data).hexdigest() != digest:
        raise SystemExit(f"Hash mismatch in {name}")

for row in (root / "SHA256SUMS").read_text().splitlines():
    digest, name = row.split()
    verify((root / name).read_bytes(), digest, name)
print("Release manifest passed")

if sys.argv[1:] == ["fetch"]:
    folder = root / "deps"
    folder.mkdir(exist_ok=True)
    for row in (root / "dependencies.txt").read_text().splitlines():
        digest, url = row.split()
        target = folder / url.split("/")[-1]
        if target.exists():
            verify(target.read_bytes(), digest, target)
            continue
        with urlopen(url, timeout=45) as stream:
            data = stream.read()
        verify(data, digest, target)
        with target.open("xb") as stream:
            stream.write(data)
    print("All prerequisite sources verified")

