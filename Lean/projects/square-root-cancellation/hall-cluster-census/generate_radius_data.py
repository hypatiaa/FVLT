"""Translate the reconciled native census JSON into literal Lean rows."""

import json
import sys
from pathlib import Path


FIELDS = ("cutoff", "pos", "neg", "matched", "boundary", "budget",
          "positiveSlots", "negativeSlots", "weight")


def point(row, matched=None, weight=None):
    full = row["full"]
    count = full["matched"] if matched is None else matched
    return (row["x"], full["positives"], full["negatives"], count,
            full["endpoint"], full["budget"], full["positives"] - count,
            full["negatives"] - count, full["weight"] if weight is None else weight)


def literal(numbers):
    return "⟨" + ", ".join(map(str, numbers)) + "⟩"


def lean_list(rows, render=literal):
    return "[\n  " + ",\n  ".join(render(row) for row in rows) + "\n]"


def window(row):
    pass_mode = row["numerator"] == 1250
    return (
        literal((row["first"], row["last"], row["numerator"], row["denominator"],
                 str(pass_mode).lower())).removesuffix("⟩")
        + ", " + lean_list(row["blocks"]).replace("\n", "\n  ") + "⟩"
    )


def main(census, transition, output):
    data = json.loads(census.read_text(encoding="utf-8"))
    changes = json.loads(transition.read_text(encoding="utf-8"))
    fifty = next(row for row in data["fresh"] if row["x"] == 50_000_000)
    wide = next(row for row in data["controls"]
                if row["x"] == 50_000_000 and row["radius_num"] == 1250)
    source = """-- Generated from the reconciled native CENSUS.json.
namespace FVLT.RadiusCensus

structure Point where
""" + "\n".join(f"  {name} : Nat" for name in FIELDS) + """
  deriving DecidableEq

def points : List Point :=
""" + lean_list(map(point, data["fresh"])) + """

def narrow50m : Point := """ + literal(point(fifty)) + """
def wide50m : Point := """ + literal(point(fifty, wide["matched"], wide["optimal_weight"])) + """

structure Block where
  first : Nat
  last : Nat
  pass : Nat
  fail : Nat
  undecided : Nat

structure Window where
  first : Nat
  last : Nat
  num : Nat
  den : Nat
  pass : Bool
  blocks : List Block

def windows : List Window :=
""" + lean_list(data["windows"], window) + """

structure RadiusPoint where
  numerator : Nat
  point : Point

def transitionPoints : List RadiusPoint :=
""" + lean_list(sorted(changes["points"].items(), key=lambda row: int(row[0])), lambda row:
    f"⟨{row[0]}, " + literal((
        fifty["x"], row[1]["p"], row[1]["n"], row[1]["m"], fifty["full"]["endpoint"],
        fifty["full"]["budget"], row[1]["positive_deficit"], row[1]["negative_deficit"],
        row[1]["weight"],
    )) + "⟩") + """

def interiorTargetGains : List (Nat × Nat) :=
""" + lean_list(
    [(r["rank"], r["count"]) for r in changes["added_by_target_rank"] if r["group"] == "interior"],
    lambda row: f"({row[0]}, {row[1]})",
) + """

def fullTargetGains : List (Nat × Nat) :=
""" + lean_list(
    [(r["rank"], r["count"]) for r in changes["added_by_target_rank"] if r["group"] == "full"],
    lambda row: f"({row[0]}, {row[1]})",
) + """

def highInteriorSourceRanks : List (Nat × List Nat) :=
""" + lean_list(
    changes["added_high_interior_neighbors"],
    lambda r: "(" + str(r["rank"]) + ", [" +
        ", ".join(str(s["rank"]) for s in r["selected_sources"]) + "])",
) + """

end FVLT.RadiusCensus
"""
    output.write_bytes(source.encode("utf-8"))


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]))
