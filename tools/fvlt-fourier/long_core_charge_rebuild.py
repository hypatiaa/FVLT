"""Rebuild the packaged saved ledger from the archived long-core replays."""

import argparse
from collections import defaultdict
import csv
import hashlib
import json
from pathlib import Path
import tarfile

from long_core_charge import _charge

ARCHIVE_HASHES = {
    "SCOUT_LONG_CORE.tar.gz": "ab026634b5ac7607eb46799a775861a660600e7d667545b636e90149b0001b25",
    "SCOUT_HIGH_RANKS.tar.gz": "ef7439180879bd2a8829535c002c0d7e4dc62dc8ca81d8490e60d41f1ec90462",
}


def _archive(path):
    if hashlib.sha256(path.read_bytes()).hexdigest() != ARCHIVE_HASHES[path.name]:
        raise ValueError(f"Archive SHA-256 mismatch for {path.name}")
    return tarfile.open(path, "r:gz")


def _columns(path):
    with path.open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def _rows(archive, filename, tag):
    lines = archive.extractfile(filename).read().decode().splitlines()
    return [[int(v) for v in line.split()[1:]] for line in lines if line.startswith(tag + " ")]


def build(root):
    long_core = root / "HALL_LONG_CORE_20261206"
    joint = root / "HALL_JOINT_CHARGE_20261206"
    saved = {(int(r["X"]), int(r["core"])): r for r in _columns(long_core / "saved-cores.tsv")}
    higher = {(int(r["X"]), int(r["core"])): r for r in _columns(long_core / "higher-ranks.tsv")}
    cutoffs = {}
    groups = defaultdict(list)
    with _archive(long_core / "SCOUT_HIGH_RANKS.tar.gz") as archive:
        for x, i, group, positive, supply, matched, deficit in _rows(archive, "high-opt.tsv", "high_opt"):
            groups[x, i].append({"ranks": [8, 10] if group == 8 else [group], "positives": positive,
                                 "candidateNegatives": supply, "matched": matched, "deficit": deficit})
    with _archive(long_core / "SCOUT_LONG_CORE.tar.gz") as archive:
        for summary in _columns(joint / "joint-summary.tsv"):
            x = int(summary["X"])
            rows = []
            for xx, i, a, b, p, n, lp, ln in _rows(archive, f"{x}.saved.tsv", "long_core"):
                if xx != x:
                    raise ValueError("Archive row cutoff mismatch")
                s, h = saved[x, i], higher[x, i]
                ch = _charge(*(int(r[k]) for r, k in (
                    (h, "signed_core"), (h, "low_halo"), (h, "high_neg_inside"),
                    (h, "high_matched"), (s, "collar_left"), (s, "collar_right"))))
                if (int(s["h_I"]) != p - n or int(s["P_246"]) != lp or int(s["N_246"]) != ln
                        or ch["fixedCoreCharge"] != int(h["exact_fixed_core_joint"])):
                    raise ValueError("Archive row and source ledgers disagree")
                rows.append({"startProduct": str(a), "endProduct": str(b), **ch,
                             "lowPositivesInside": lp, "lowNeighbors": ln,
                             "savedInteriorCharge": p - n, "savedCoreCollarCharge": int(s["joint_rank6"]),
                             "highGroups": groups[x, i]})
            if len(rows) != int(summary["cores"]):
                raise ValueError("Archive core count and source summary disagree")
            cutoffs[str(x)] = {"cores": rows,
                               "expectedFixedCoreCharge": sum(r["fixedCoreCharge"] for r in rows),
                               "savedFullGraphCharge": int(summary["interior"]) + int(summary["charge"]),
                               "savedFullGraphExteriorCharge": int(summary["charge"]),
                               "savedFullGraphAllowance": int(summary["allowance"])}
    return {"version": 1, "evidence": {
        "archiveSha256": ARCHIVE_HASHES,
        "longCoreReport": "HALL_LONG_CORE_20261206/REPORT.md",
        "jointChargeReport": "HALL_JOINT_CHARGE_20261206/REPORT.md",
        "atlas": "https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/evidence/mobius-interval-union/#joint-hall-collars",
    }, "cutoffs": cutoffs}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workspace", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    fixture = Path(__file__).with_name("long_core_charge_ledgers.json")
    computed = (json.dumps(build(args.workspace), indent=2) + "\n").encode()
    if args.verify:
        if fixture.read_bytes() != computed:
            raise SystemExit("Packaged ledger bytes disagree with the archive rebuild.")
        print("Packaged ledger matches the archive rebuild.")
    else:
        fixture.write_bytes(computed)
