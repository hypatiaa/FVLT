"""Reconcile the native output, independent Scout receipts, and MCP tests."""

import json
from collections import defaultdict
from hashlib import sha256
from math import isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent

POINT = ("x positives negatives endpoint matched weight budget defect allowance rank_relaxed "
         "rank_mask rank4_alone").split()
JOINT = ("x cores clusters interior interior_positive cluster_joint cluster_positive supply_overlap "
         "selected_overlap edge_demand deep_demand outside_charge selected_six fresh_six "
         "unreserved_peaks reserved_peaks defect reverse_defect weight").split()
CLUSTER = ("x id first last low_demand high_demand six_demand other_demand low_supply "
           "high_fresh cluster_supply core_charge joint_charge raw_left raw_right reserved_left "
           "reserved_right prefixes_left prefixes_right positive_left positive_right "
           "unmatched_positive unmatched_negative").split()


def parse(path):
    points, joints, clusters, unmatched = {}, {}, defaultdict(list), defaultdict(list)
    done = set()
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line:
            continue
        tag, *values = line.split()
        if tag == "census_done":
            done.add(int(values[0]))
        elif tag in {"point", "joint", "cluster", "unmatched"}:
            headers = {"point": POINT, "joint": JOINT, "cluster": CLUSTER,
                       "unmatched": ("x", "rank", "region", "positive", "negative")}[tag]
            row = dict(zip(headers, map(int, values), strict=True))
            x = row["x"]
            if tag == "point":
                points[x] = row
            elif tag == "joint":
                joints[x] = row
            elif tag == "cluster":
                clusters[x].append(row)
            else:
                unmatched[x].append(row)
    assert set(points) == set(joints) == done
    return [(points[x], joints[x], clusters[x], unmatched[x]) for x in sorted(done)]


def audit_points(paths):
    records = []
    for path in paths:
        for p, j, clusters, unmatched in parse(path):
            x = p["x"]
            assert isqrt(x) == p["budget"]
            assert p["defect"] == p["positives"] - p["matched"] == j["defect"]
            assert j["reverse_defect"] == p["negatives"] - p["matched"]
            assert p["weight"] == j["weight"] == 2*(j["defect"] + j["reverse_defect"]) + p["endpoint"]
            assert (p["weight"] <= p["budget"]) == (j["defect"] <= p["allowance"])
            assert j["clusters"] == len(clusters) and j["cores"] >= j["clusters"]
            assert j["cluster_joint"] + j["outside_charge"] == p["defect"]
            assert j["reserved_peaks"] == j["selected_six"] - j["fresh_six"]
            assert sum(c["core_charge"] for c in clusters) == j["interior"]
            assert sum(c["joint_charge"] for c in clusters) == j["cluster_joint"]
            assert sum(max(0, c["joint_charge"]) for c in clusters) == j["cluster_positive"]
            assert sum(c["reserved_left"] + c["reserved_right"] for c in clusters) == j["reserved_peaks"]
            assert sum(c["raw_left"] + c["raw_right"] for c in clusters) == j["unreserved_peaks"]
            assert sum(u["positive"] for u in unmatched) == j["defect"]
            assert sum(u["negative"] for u in unmatched) == j["reverse_defect"]
            low = sum(c["low_demand"] - c["low_supply"] for c in clusters)
            high = sum(c["high_demand"] - c["high_fresh"] for c in clusters)
            assert low + high == j["interior"]
            records.append(dict(
                x=x, full=p, same_cut=j, clusters=clusters, unmatched=unmatched,
                low_interior=low, high_interior=high,
                tested_prefixes=sum(c["prefixes_left"] + c["prefixes_right"] for c in clusters),
                positive_prefixes=sum(c["positive_left"] + c["positive_right"] for c in clusters),
            ))
    return sorted(records, key=lambda r: r["x"])


def audit_windows(path):
    windows = []
    for line in path.read_text(encoding="utf-8").splitlines():
        values = line.split()
        if not values:
            continue
        if len(values) == 5 and values[0].isdigit():
            first, last, numerator, denominator, block = map(int, values)
            windows.append(dict(first=first, last=last, numerator=numerator, denominator=denominator,
                                block_size=block, ranges=[], blocks=[]))
        elif values[0] == "range":
            windows[-1]["ranges"].append(list(map(int, values[1:])))
        elif values[0] == "block":
            windows[-1]["blocks"].append(list(map(int, values[1:])))
    for row in windows:
        cursor = row["first"]
        counts = {-1: 0, 0: 0, 1: 0}
        for start, end, kind in row["ranges"]:
            assert start == cursor and end >= start
            cursor = end + 1
            counts[kind] += end - start + 1
        assert cursor == row["last"] + 1
        assert tuple(counts[k] for k in (1,-1,0)) == tuple(
            sum(block[i] for block in row["blocks"]) for i in (2,3,4)
        )
        row.update(pass_cutoffs=counts[1], fail_cutoffs=counts[-1], undecided_cutoffs=counts[0])
    return windows


def main():
    paths = [HERE / name for name in ("PILOT.tsv", "DENSE-CHECKPOINTS.tsv", "LARGE.tsv")]
    fresh = audit_points(paths)
    by_cutoff = {r["x"]: r for r in fresh}
    assert len(by_cutoff) == len(fresh)
    archived = json.loads((HERE / "ARCHIVED_MCP.json").read_text(encoding="utf-8"))
    for row in archived:
        c, t = row["longCoreCharge"], row["rankShellTransport"]
        x = row["cutoff"]
        assert t["optimum"]["hall_deficiency"] == c["savedFullGraphCharge"]
        if x in by_cutoff:
            fresh_result = by_cutoff[x]
            assert fresh_result["full"]["weight"] == t["optimum"]["absolute_unmatched"]
            assert fresh_result["same_cut"]["defect"] == c["savedFullGraphCharge"]
    controls_path = HERE / "RADIUS-CONTROLS.tsv"
    controls = [list(map(int, line.split()[1:])) for line in controls_path.read_text(
        encoding="utf-8").splitlines() if line.startswith("radius ")]
    for x, num, greedy, optimal, matched in controls:
        assert optimal <= greedy
        if num == 1151:
            assert optimal == by_cutoff[x]["full"]["weight"]
            assert matched == by_cutoff[x]["full"]["matched"]
    sweep_path = HERE / "FAILURE-WINDOWS.tsv"
    windows = audit_windows(sweep_path)
    paths.extend([controls_path, sweep_path, HERE / "SCOUT-PREFIXES.json",
                  HERE / "ARCHIVED_MCP.json", HERE / "FRESH_LONG_CORES.json",
                  HERE / "SORTED_LONG_CORES.json", HERE / "census.cpp", HERE / "radius_controls.cpp"])
    return dict(
        sha256={path.name: sha256(path.read_bytes()).hexdigest() for path in paths},
        fresh=fresh,
        controls=[dict(x=x, radius_num=num, greedy_weight=g, optimal_weight=o, matched=m)
                  for x, num, g, o, m in controls],
        windows=windows,
        exceptions=[r["x"] for r in fresh if r["full"]["weight"] > r["full"]["budget"]],
    )


if __name__ == "__main__":
    report = main()
    (HERE / "CENSUS.json").write_bytes((json.dumps(report, indent=2) + "\n").encode())
    print(f"{len(report['fresh'])} fresh exact checkpoints, failures {report['exceptions']}")
