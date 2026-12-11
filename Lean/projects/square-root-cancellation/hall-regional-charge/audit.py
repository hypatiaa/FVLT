"""Verify the regional identities and emit the cross-cutoff census."""

from collections import defaultdict
from hashlib import sha256
from itertools import accumulate
from math import gcd, isqrt
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
PEAK = 73_791_943
FIELDS = (
    "index first_product last_product demand neighbors charge "
    "inner_demand inner_supply inner_omitted inner_holes "
    "collar_demand collar_supply collar_omitted collar_holes "
    "left_supply right_supply supply_26 supply_other shared_supply"
).split()
RANK_FIELDS = [f"{side}_{r}" for r in range(2, 15, 2) for side in ("demand", "supply")]


def make_region(fields):
    row = dict(zip(FIELDS + RANK_FIELDS, map(int, fields), strict=True))
    assert row["first_product"] <= row["last_product"]
    for part in ("inner", "collar"):
        assert 0 <= row[f"{part}_omitted"] <= row[f"{part}_demand"]
        assert 0 <= row[f"{part}_holes"] <= row[f"{part}_supply"]
        row[f"{part}_correction"] = row[f"{part}_holes"] - row[f"{part}_omitted"]
    row["hull_demand"] = row["inner_demand"] + row["collar_demand"]
    row["hull_supply"] = row["inner_supply"] + row["collar_supply"]
    row["hull_signed"] = row["hull_demand"] - row["hull_supply"]
    row["exterior_supply"] = row["left_supply"] + row["right_supply"]
    assert row["demand"] == row["hull_demand"] - row["inner_omitted"] - row["collar_omitted"]
    assert row["neighbors"] == row["hull_supply"] - row["inner_holes"] - row["collar_holes"] + row["exterior_supply"]
    assert row["neighbors"] == row["supply_26"] + row["supply_other"] - row["shared_supply"]
    assert 0 <= row["shared_supply"] <= min(row["supply_26"], row["supply_other"])
    assert row["demand"] == sum(row[f"demand_{r}"] for r in range(2, 15, 2))
    assert row["neighbors"] == sum(row[f"supply_{r}"] for r in range(2, 15, 2))
    row["exclusive_26"] = row["supply_26"] - row["shared_supply"]
    row["charge_26"] = row["demand_2"] + row["demand_6"] - row["exclusive_26"]
    row["charge_other"] = row["demand"] - row["demand_2"] - row["demand_6"] - row["supply_other"]
    assert row["charge"] == row["demand"] - row["neighbors"] > 0
    assert row["charge"] == row["charge_other"] + row["charge_26"]
    assert row["charge"] == row["hull_signed"] + row["inner_correction"] + row["collar_correction"] - row["exterior_supply"]
    return row


def verify_gap(prev, current, x):
    a, b = prev["last_product"], current["first_product"]
    # Verify the strict gap > 2R by squaring only after checking its sign.
    num, den = 4 * x * 1151**2, 1_000_000
    excess = (b-a)*den-num
    assert excess > 0 and excess**2 > 4*a*den*num


def summarize(rows, info, x, population_d, population_s, deficiency):
    n, q, outside_d, outside_s = info
    assert len(rows) == n
    for prev, current in zip(rows, rows[1:]):
        assert current["index"] == prev["index"]+1
        verify_gap(prev, current, x)
    summed = {key: sum(r[key] for r in rows) for key in (
        "demand", "neighbors", "charge", "charge_26", "charge_other", "shared_supply",
        "exclusive_26", "hull_demand", "hull_supply", "hull_signed",
        "inner_correction", "collar_correction", "exterior_supply",
    )}
    assert summed["charge"] == q == deficiency
    assert summed["hull_demand"] + outside_d == population_d
    assert summed["hull_supply"] + outside_s == population_s
    assert summed["charge"] == (
        population_d - population_s - (outside_d - outside_s)
        + summed["inner_correction"] + summed["collar_correction"] - summed["exterior_supply"]
    )
    return summed | {
        "regions": n, "max_charge": max((r["charge"] for r in rows), default=0),
        "signed_hull_prefix_max": max(map(abs, accumulate(r["hull_signed"] for r in rows)), default=0),
        "signed_hull_l1": sum(abs(r["hull_signed"]) for r in rows),
        "hulls_below_charge": sum(r["hull_signed"] < r["charge"] for r in rows),
        "outside_signed": outside_d-outside_s,
    }


points, groups, totals, hashes = {}, defaultdict(list), {}, {}
for name in ("small", "window", "tight", "large"):
    path = HERE / f"NUCLEUS-{name}.tsv"
    if not path.exists():
        continue
    raw = path.read_bytes()
    hashes[path.name] = sha256(raw).hexdigest()
    for line in raw.decode().splitlines():
        row = line.split()
        if row[0] == "point":
            x, p, n, m, plus, minus, v, b = map(int, row[1:])
            assert p-m == plus and n-m == minus and v == 2*(p-n)+b and abs(b) <= 2
            points[x] = {"P": p, "N": n, "M": m, "plus": plus, "minus": minus,
                         "V": v, "B": b, "per_side_budget": isqrt(x), "receipt": path.name}
        elif row[0] == "regional":
            groups[int(row[1]), row[2]].append(make_region(row[3:]))
        elif row[0] == "total":
            totals[int(row[1]), row[2]] = tuple(map(int, row[3:]))

# Auditing a snapshot while a run is writing validates only fully emitted cuts.
complete = {x for x in points if (x, "forward") in totals and (x, "reverse") in totals}
previous = {"forward": None, "reverse": None}
for x in sorted(complete):
    point = points[x]
    for side in ("forward", "reverse"):
        rows = groups[x, side]
        p, n, d = (("P", "N", "plus") if side == "forward" else ("N", "P", "minus"))
        summary = summarize(rows, totals[x, side], x, point[p], point[n], point[d])
        hulls = {(r["first_product"],r["last_product"]) for r in rows}
        summary["hulls_identical_to_previous_solve"] = None if previous[side] is None else len(hulls & previous[side])
        previous[side] = hulls
        point[side] = summary

checks = {PEAK: (1008, 2377), 259_573_633: (3031, 3233), 500_000_000: (1824, 2063)}
for x, pair in checks.items():
    if x in complete:
        assert (points[x]["plus"], points[x]["minus"]) == pair
if PEAK in complete:
    peak = points[PEAK]["reverse"]
    assert (peak["regions"], peak["max_charge"], peak["shared_supply"]) == (24, 950, 466837)
    assert (peak["charge_other"], peak["charge_26"]) == (-122248, 124625)

small = [points[x] for x in sorted(complete) if x <= 1500]
small_checks = [p[side] for p in small for side in ("forward", "reverse")]
small_summary = {"cutoffs": len(small), "orientations": len(small_checks),
                 "positive_correction_count": sum(s["charge"] > s["hull_signed"] for s in small_checks),
                 "nonempty_orientation_count": sum(s["regions"] > 0 for s in small_checks)}

interval_certificate = None
verified_intervals = set()
interval_hashes = {}
envelopes = {}
for interval_path in sorted(HERE.glob("NUCLEUS-intervals-*.tsv")):
    raw = interval_path.read_bytes()
    checked, expected_count, last_end = set(), None, {}
    for line in raw.decode().splitlines():
        row = line.split()
        if row[0] == "interval":
            x, side, index, lo, hi, signed = int(row[1]), row[2], *map(int, row[3:])
            assert x in complete and x//2 < lo <= hi <= x
            assert (x,side,index) not in checked and last_end.get((x,side),0) < lo
            expected = groups[x,side][index]
            assert expected["index"] == index
            assert signed == (2 if side == "forward" else -2)*expected["hull_signed"]
            last_end[x,side] = hi
            envelopes[x,side] = (envelopes.get((x,side),(lo,hi))[0],hi)
            checked.add((x,side,index))
        elif row[0] == "checked":
            expected_count = int(row[1])
    if expected_count is not None:
        assert len(checked) == expected_count and verified_intervals.isdisjoint(checked)
        verified_intervals.update(checked)
        interval_hashes[interval_path.name] = sha256(raw).hexdigest()
if interval_hashes:
    keys = {(x, side, r["index"]) for x in complete if x > 1500
            for side in ("forward", "reverse") for r in groups[x,side]}
    interval_certificate = {"receipts": interval_hashes, "independently_sieved_hulls": len(verified_intervals),
                            "full_coverage": verified_intervals == keys}

def mobius(n):
    sign, divisor = 1, 2
    while divisor*divisor <= n:
        if n % divisor == 0:
            n //= divisor
            if n % divisor == 0:
                return 0
            sign = -sign
        divisor += 1
    return -sign if n > 1 else sign


one_hull = None
if (PEAK,"reverse") in envelopes:
    lo, hi = envelopes[PEAK,"reverse"]
    assert (lo, hi) == (36_895_979, PEAK)
    dropped = [(n,mobius(n)) for n in range(PEAK//2+1,lo) if gcd(n,6) == 1]
    assert dropped == [(36_895_973,-1),(36_895_975,0)]
    signed_sum = points[PEAK]["V"] - sum(weight for _,weight in dropped)
    assert signed_sum % 2 == 0
    a = -signed_sum//2
    c = points[PEAK]["minus"]-a
    assert (a,c) == (1369,1008)
    one_hull = {"cutoff": PEAK, "orientation": "reverse", "interval": [lo,hi],
                "omitted_band_coefficients": dropped, "A": a, "C": c,
                "deficit": points[PEAK]["minus"]}

result = {"native_receipt_hashes": hashes, "small_cutoff_control": small_summary,
          "interval_certificate": interval_certificate,
          "one_hull_peak_control": one_hull,
          "cutoffs": {x: points[x] for x in sorted(complete) if x > 1500}}
(HERE/"REGIONAL_AUDIT.json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8", newline=chr(10))
for x in sorted(complete):
    if x <= 1500:
        continue
    p = points[x]
    for side in ("forward", "reverse"):
        s = p[side]
        print(x, side, *(s[k] for k in ("regions", "charge", "max_charge", "hull_signed",
              "inner_correction", "collar_correction", "exterior_supply", "shared_supply", "hulls_below_charge")))
