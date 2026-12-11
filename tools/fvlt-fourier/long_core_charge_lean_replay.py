"""Render a small fresh Hall certificate as a self-contained Lean replay."""

import argparse
import json
from pathlib import Path

from long_core_charge import _band, _near, long_core_charge


def _shell(row):
    return f"⟨{row[0]}, {row[1]}, {row[2]}⟩"


def _list(items):
    return "[" + ", ".join(items) + "]"


def _shells(rows):
    return _list(_shell(row) for row in rows)


def _hall(positives, neighbors):
    return f"⟨{_shells(positives)}, {_shells(neighbors)}, ({len(positives) - len(neighbors)})⟩"


def render(certificate):
    cutoff = certificate["cutoff"]
    if type(cutoff) is not int or not 1 <= cutoff <= 50_000:
        raise ValueError("Lean replay generation requires a fresh identity certificate.")
    cores = [{k: row[k] for k in ("startProduct", "endProduct")} for row in certificate["cores"]]
    checked = long_core_charge(mode="check", cutoff=cutoff, cores=cores, certificate=certificate)
    p, n, _ = _band(cutoff)
    rn, rd = cutoff * 1151**2, 1_000_000
    rows = certificate["cores"]
    if len(p) + len(n) > 200:
        raise ValueError("The self-contained kernel-reduction replay supports up to 200 actual band vertices.")
    source = Path(__file__).with_name("LongCoreCharge.lean").read_text(encoding="utf-8")
    definitions = [
        "namespace FVLT.LongCoreCharge", "",
        f"def replayPositives : List Shell := {_shells(s.encode() for s in p)}",
        f"def replayNegatives : List Shell := {_shells(s.encode() for s in n)}",
        "def replayWitnesses : List HallWitness := " +
        _list(_hall(row["selected"], row["neighbors"]) for row in rows),
    ]
    anchors = []
    proofs = []
    for row in rows:
        a, b = int(row["startProduct"]), int(row["endProduct"])
        anchors.append(_shells(s.encode() for s in p if s.rank == 4 and a <= s.product <= b))
        for group in row["highGroups"]:
            ranks = group["ranks"]
            rank_list = _list(map(str, ranks))
            demand = _shells(s.encode() for s in p if s.rank in ranks and a <= s.product <= b)
            supply = _shells(s.encode() for s in n if s.rank in ranks)
            matching = _list(f"({_shell(ps)}, {_shell(ns)})" for ps, ns in group["matching"])
            hall = _hall(group["hallPositives"], group["hallNeighbors"])
            proofs.append(f"example : checkHigh {rn} {rd}\n"
                          f"    ⟨{demand}, {supply}, {rank_list}, {matching}, {hall}⟩ = true := by decide")
    definitions.append(f"def replayAnchors : List (List Shell) := {_list(anchors)}")
    ordered_separation = all(
        int(first["endProduct"]) < int(second["startProduct"]) and
        not _near(int(first["endProduct"]), int(second["startProduct"]), 16 * rn)
        for first, second in zip(rows, rows[1:])
    )
    if ordered_separation and not checked["joint"]["selectedOverlapExcess"] and not checked["sharedNeighborCount"]:
        proofs += [
            f"theorem replay_separation : checkSeparated {rn} {rd} replayAnchors = true := by decide",
            "theorem replay_neighbors :",
            f"    checkFamily {rn} {rd} replayPositives replayNegatives replayWitnesses = true := by decide",
        ]
    else:
        proofs.append(f"theorem replay_anchor_runs : replayAnchors.all (checkCoreAnchors {rn} {rd}) = true := by decide")
    joint = checked["joint"]
    proofs += [
        "theorem replay_joint_charge :",
        f"    checkJointCharge {rn} {rd} replayPositives replayNegatives replayWitnesses",
        f'      ({joint["fixedCoreCharge"]}) {joint["selectedOverlapExcess"]} {joint["neighborOverlapExcess"]} = true := by decide',
    ]
    return source + "\n" + "\n".join(definitions + [""] + proofs + ["", "end FVLT.LongCoreCharge", ""])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    supplied = json.loads(args.certificate.read_text(encoding="utf-8-sig"))
    args.output.write_text(render(supplied.get("certificate", supplied)), encoding="utf-8")
