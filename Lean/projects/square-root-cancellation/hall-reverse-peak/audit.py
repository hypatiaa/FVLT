"""Check the native reverse census and compare the archived forward cuts."""

from collections import defaultdict
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
PEAK = 73_791_943
RANKS = range(2, 15, 2)
PAIR_RANKS = (1 << (2 // 2)) | (1 << (6 // 2))


def audit_cut(rows, reverse):
    ranks = [list(map(int, row)) for row in rows["rank"]]
    incidence = [list(map(int, row)) for row in rows["incidence"]]
    regions = [list(map(int, row)) for row in rows["region"]]
    (cut,) = rows["cut"]
    demand, supply, charge, repeated, count, zero, maximum = map(int, cut)
    assert sum(row[1] for row in ranks) == demand
    assert sum(row[2] for row in ranks) == supply
    assert all(bits and count > 0 for _, bits, count in incidence)
    for rank, _, count_by_rank, same_rank in ranks:
        masks = [(bits, n) for target, bits, n in incidence if target == rank]
        assert sum(n for _, n in masks) == count_by_rank
        assert sum(n for bits, n in masks if bits & (1 << (rank // 2))) == same_rank
    assert sum((bits.bit_count() - 1) * n for _, bits, n in incidence) == repeated
    assert demand - supply == charge == reverse
    assert len(regions) == count
    assert sum(r[3] for r in regions) == demand
    assert sum(r[4] for r in regions) == supply
    assert sum(r[5] for r in regions) == charge
    assert sum(r[5] == 0 for r in regions) == zero
    assert max((r[5] for r in regions), default=0) == maximum
    assert all(r[3] - r[4] == r[5] >= 0 for r in regions)
    for j, rank in enumerate(RANKS):
        totals = next((r[1:3] for r in ranks if r[0] == rank), [0, 0])
        assert [sum(r[6 + 2*j + k] for r in regions) for k in range(2)] == totals

    demand_26 = sum(n for rank, n, _, _ in ranks if rank in (2, 6))
    supply_26 = sum(n for _, bits, n in incidence if bits & PAIR_RANKS)
    supply_rest = sum(n for _, bits, n in incidence if bits & ~PAIR_RANKS)
    shared = sum(n for _, bits, n in incidence if bits & PAIR_RANKS and bits & ~PAIR_RANKS)
    assert supply_26 + supply_rest - shared == supply
    return {
        "demand": demand, "distinct_supply": supply, "charge": charge,
        "demand_supply_same_rank_by_rank": ranks,
        "target_rank_source_mask_counts": incidence,
        "duplicate_rank_incidences": repeated,
        "geometric_regions": count, "zero_charge_regions": zero,
        "largest_region_charge": maximum,
        "rank_2_and_6_demand": demand_26, "rank_2_and_6_supply": supply_26,
        "other_rank_demand": demand - demand_26, "other_rank_supply": supply_rest,
        "shared_supply": shared, "exclusive_rank_2_and_6_supply": supply_26 - shared,
        "sum_of_separate_charges": charge - shared,
    }


native = HERE / "NUCLEUS_REVERSE.tsv"
records = defaultdict(lambda: defaultdict(list))
points = {}
done = set()
for line in native.read_text().splitlines():
    fields = line.split()
    kind = fields[0]
    if kind == "point":
        x, p, n, matching, forward, reverse, v, boundary = map(int, fields[1:])
        assert x not in points
        assert p - matching == forward and n - matching == reverse
        assert v == 2 * (p - n) + boundary and abs(boundary) <= 2
        points[x] = {"P": p, "N": n, "M": matching, "delta_plus": forward,
                     "delta_minus": reverse, "V": v, "B": boundary,
                     "K": max(forward, reverse), "floor_sqrt_X": isqrt(x)}
    elif kind in ("rank", "incidence", "region", "cut"):
        x, mode = int(fields[1]), fields[2]
        records[x, mode][kind].append(fields[3:])
    elif kind == "done":
        done.add(int(fields[1]))

assert done == points.keys() == {PEAK, 68_226_537, 77_774_198, 6_494_029,
                                50_000_000, 100_000_000, 170_000_000}
for x, point in points.items():
    for mode in ("minimal", "complement"):
        point[mode] = audit_cut(records[x, mode], point["delta_minus"])
    small, large = point["minimal"], point["complement"]
    assert small["zero_charge_regions"] == 0
    assert small["demand"] <= large["demand"]
    assert large["demand"] - small["demand"] == large["distinct_supply"] - small["distinct_supply"]
assert [points[PEAK][k] for k in ("M", "delta_plus", "delta_minus", "V", "B")] == [1_399_408, 1008, 2377, -2739, -1]

archived = {}
for path in sorted((HERE / "scout-profiles").glob("*.profile.tsv")):
    rows = [line.split() for line in path.read_text().splitlines() if line]
    head = next(r for r in rows if r[0] == "point")
    x, p, n, b_abs, matching, absolute_weight, budget, forward = map(int, head[1:9])
    ranks = []
    for row in rows:
        if row[0] == "rank":
            _, rank, pos, neg, selected_pos, reached_neg = map(int, row[1:7])
            ranks.append([rank, neg - reached_neg, pos - selected_pos])
    reverse = n - matching
    demand = sum(row[1] for row in ranks)
    supply = sum(row[2] for row in ranks)
    assert p - matching == forward and demand - supply == reverse
    assert absolute_weight == 2 * (forward + reverse) + b_abs and budget == isqrt(x)
    archived[x] = {"source_file": path.name, "sha256": sha256(path.read_bytes()).hexdigest(),
                   "P": p, "N": n, "M": matching, "abs_B": b_abs, "delta_plus": forward,
                   "delta_minus": reverse, "K": max(forward, reverse), "floor_sqrt_X": budget,
                   "reverse_complement_demand": demand, "reverse_complement_supply": supply,
                   "reverse_complement_by_rank": ranks}
assert len(archived) == 8

result = {"radius_squared": "X*1324801/1000000", "policy": 3,
          "native_sha256": sha256(native.read_bytes()).hexdigest(),
          "native_cutoffs": points, "archived_forward_profile_complements": archived}
(HERE / "REVERSE_AUDIT.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8", newline=chr(10))
for x, point in sorted((points | archived).items()):
    print(x, point["delta_plus"], point["delta_minus"], point["K"], point["floor_sqrt_X"])
