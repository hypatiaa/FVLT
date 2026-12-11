"""Rebuild the native regional-census and interval-sieve certificates."""

import argparse
import os
import re
import subprocess
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
SOLVER = HERE.parents[3] / "tools/fvlt-fourier/rank_transport_policy3_base.cpp"
REVERSE = HERE.parent / "hall-reverse-peak/reverse.cpp"
CENSUS_BATCHES = ("window", "tight", "large", "small")


def verify_inputs(receipt, files):
    expected = {}
    for line in receipt.splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (?:\./)?([^/]+)", line)
        if match:
            digest, name = match.groups()
            expected[name] = digest
    for name, data in files.items():
        if sha256(data).hexdigest() != expected[name]:
            raise ValueError(f"Input {name} differs from the Nucleus receipt")


def census_inputs(batch):
    receipt = (HERE / f"NUCLEUS-{batch}.tsv").read_text(encoding="utf-8")
    files = {source.name: source.read_bytes() for source in
             (HERE / "census.cpp", SOLVER, REVERSE)}
    verify_inputs(receipt, files)
    marker = b"struct Region {"
    reverse_source = files.pop("reverse.cpp")
    if reverse_source.count(marker) != 1:
        raise ValueError("Cannot isolate reverse reachability code")
    files["reachability.hpp"] = reverse_source.split(marker)[0]
    cutoffs = re.findall(r"^point (\d+) ", receipt, re.MULTILINE)
    if not cutoffs:
        raise ValueError("Empty census batch")
    return files, "census.cpp", cutoffs, None


def interval_inputs():
    rows = []
    for batch in CENSUS_BATCHES[:3]:
        receipt = (HERE / f"NUCLEUS-{batch}.tsv").read_text(encoding="utf-8")
        for line in receipt.splitlines():
            if line.startswith("regional "):
                row = line.split()
                signed_hull = int(row[9]) - int(row[10]) + int(row[13]) - int(row[14])
                rows.append(" ".join(row[1:6] + [str(signed_hull)]))
    hulls = ("\n".join(rows) + "\n").encode()
    receipt = (HERE / "NUCLEUS-intervals-all.tsv").read_text(encoding="utf-8")
    files = {"interval_check.cpp": (HERE / "interval_check.cpp").read_bytes()}
    verify_inputs(receipt, dict(files, **{"hulls.tsv": hulls}))
    return files, "interval_check.cpp", [], hulls


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-only", action="store_true")
    subcommands = parser.add_subparsers(dest="mode", required=True)
    census = subcommands.add_parser("census")
    census.add_argument("batch", choices=CENSUS_BATCHES)
    subcommands.add_parser("check-intervals")
    args = parser.parse_args()
    if args.mode == "census":
        files, source, values, input_data = census_inputs(args.batch)
    else:
        files, source, values, input_data = interval_inputs()
    if args.check_only:
        print(f"Verified pinned inputs for {source}")
        return
    with TemporaryDirectory(prefix="fvlt-regional-hall-") as scratch:
        build = Path(scratch)
        for name, data in files.items():
            (build / name).write_bytes(data)
        executable = build / "replay"
        subprocess.run(
            [os.environ.get("CXX", "g++"), "-O3", "-std=c++20", source, "-o", str(executable)],
            cwd=build, check=True,
        )
        subprocess.run([str(executable), *values], cwd=build, input=input_data, check=True)


if __name__ == "__main__":
    main()
