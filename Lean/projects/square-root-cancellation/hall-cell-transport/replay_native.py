"""Rebuild the native adjacent-cell point and whole-window certificates."""

import argparse
import os
import re
import subprocess
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
SOLVER = HERE.parents[3] / "tools/fvlt-fourier/rank_transport_policy3_base.cpp"


def build_inputs(mode):
    receipt = (HERE / f"NUCLEUS-{mode}.tsv").read_text(encoding="utf-8")
    expected = {name: digest for digest, name in re.findall(
        r"^([0-9a-f]{64})  \./(\w+\.cpp)$", receipt, re.MULTILINE
    )}
    sources = {path.name: path.read_bytes() for path in (SOLVER, HERE / "cell_transport.cpp")}
    if mode == "window":
        sources["window.cpp"] = (HERE / "window.cpp").read_bytes()
    for name, data in sources.items():
        if sha256(data).hexdigest() != expected[name]:
            raise ValueError(f"Source differs from the Nucleus receipt: {name}")
    if mode == "window":
        marker = b"int main(int argc"
        body = sources["cell_transport.cpp"]
        if body.count(marker) != 1:
            raise ValueError("Cannot isolate the checked cell implementation")
        sources["cells_reused.hpp"] = body.split(marker)[0]
        return sources, "window.cpp", []
    cutoffs = re.findall(r"^band (\d+) ", receipt, re.MULTILINE)
    if not cutoffs:
        raise ValueError("Empty point ledger")
    return sources, "cell_transport.cpp", ["0", *cutoffs]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("mode", choices=("ledger", "window"))
    args = parser.parse_args()
    sources, entry, values = build_inputs(args.mode)
    if args.check_only:
        print(f"Verified pinned source inputs for {args.mode}")
        return
    with TemporaryDirectory(prefix="fvlt-cell-hall-") as scratch:
        build = Path(scratch)
        for name, data in sources.items():
            (build / name).write_bytes(data)
        executable = build / "replay"
        subprocess.run(
            [os.environ.get("CXX", "g++"), "-O3", "-std=c++20", entry, "-o", str(executable)],
            cwd=build, check=True,
        )
        subprocess.run([str(executable), *values], cwd=build, check=True)


if __name__ == "__main__":
    main()
