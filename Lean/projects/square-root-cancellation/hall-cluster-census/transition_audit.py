"""Verify added neighbors and reconcile the frozen cut with both optima."""

import json
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from math import isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent
CENSUS = HERE
X = 50000000
CORE, HIGH = 15, 14
EDGES = {(4, 2), (4, 6), (8, 6), (8, 10), (10, 8)}


def allowed(p, n):
    return p == n or (p, n) in EDGES


def near(a, b, numerator):
    a, b = sorted((a, b))
    rn, den = X * numerator**2, 1000**2
    excess = max(0, (b-a)*den - rn)
    return excess**2 <= 4*a*den*rn


@cache
def factors(n):
    support = set()
    p = 2
    while p <= n // p:
        if n % p == 0:
            support.add(p)
            n //= p
            if n % p == 0:
                return None
        p += 1
    if n > 1:
        support.add(n)
    return support


def shell(q, r, sign, rank):
    a, b = factors(q), factors(r)
    assert X//2 < q < r <= X and a is not None and b is not None
    assert not ((a | b) & {2, 3})
    assert len(a) % 2 == len(b) % 2 == sign
    assert len(a ^ b) == rank


def archived_components():
    groups = defaultdict(list)
    with (CENSUS / "DENSE-CHECKPOINTS.tsv").open(encoding="utf-8") as stream:
        for line in stream:
            if line.startswith(f"component {X} "):
                rank, q, r, s, t, _ = map(int, line.split()[2:])
                groups[rank].append((q*r, s*t))
    assert groups
    return groups


def main():
    receipt = HERE / "NUCLEUS_TRANSITION.tsv"
    points, clusters, hulls, targets, selected = {}, {}, {}, {}, {}
    counted = {}
    donors = defaultdict(dict)
    for line in receipt.read_text(encoding="utf-8").splitlines():
        tag, *values = line.split()
        if tag not in {"point", "bracket", "fixed", "gain", "cluster", "hull",
                       "neighbor", "donor", "selected"}:
            continue
        data = list(map(int, values))
        if tag == "point":
            num, den, p, n, m, plus, minus, weight = data
            assert den == 1000 and (plus, minus) == (p-m, n-m)
            assert weight == 2*(plus+minus) + 1
            points[num] = dict(p=p, n=n, m=m, positive_deficit=plus, negative_deficit=minus,
                               weight=weight, common_spares=max(plus, minus))
        elif tag in {"hull", "cluster", "selected"}:
            {"hull": hulls, "cluster": clusters, "selected": selected}[tag][data[0]] = data[1:]
        elif tag == "neighbor":
            h, q, r, rank, old, new = data
            assert (q, r) not in targets and old & new == old
            targets[q, r] = h, rank, old, new
        elif tag == "donor":
            q, r, kind, rank, a, b = data
            assert kind not in donors[q,r]
            donors[q,r][kind] = rank, a, b
        elif tag == "gain":
            rank, group, mask, count = data
            counted[rank, group, mask] = count
        elif tag == "fixed":
            fixed = data
        elif tag == "bracket":
            bracket = data
    measured, grouped = Counter(), Counter()
    high_witnesses = []
    native = archived_components()
    for (q,r), (h, rank, old, new) in targets.items():
        target = q*r
        shell(q, r, 1, rank)
        if not old:
            assert not any(
                a <= target <= b or near(a, target, 1151) or near(b, target, 1151)
                for p, blocks in native.items() if allowed(p, rank)
                for a, b in blocks
            )
        emitted = donors[q,r]
        assert sum(1 << kind for kind in emitted) == new
        for kind,(p,a,b) in emitted.items():
            shell(a,b,0,p)
            assert allowed(p,rank) and near(a*b,target,1250)
            assert any(lo <= a*b <= hi for lo,hi in native[p])
            if (1 << kind) & CORE:
                lo, hi = hulls[h]
                assert lo <= a*b <= hi
        if new & CORE and not old & CORE:
            measured[rank, 0, new] += 1
            grouped["interior", rank] += 1
            if old:
                grouped["interior_already_in_full", rank] += 1
            if new & HIGH and not new & 1:
                grouped["interior_from_high_only", rank] += 1
            if rank >= 8:
                high_witnesses.append(dict(cluster=h, negative=[q,r], rank=rank,
                                           selected_sources=[dict(kind=k, rank=p, pair=[a,b])
                                                             for k,(p,a,b) in emitted.items()
                                                             if (1 << k) & CORE]))
        if not old:
            measured[rank, 1, new] += 1
            grouped["full", rank] += 1
    assert measured == counted
    interior, demand, core_old, core_new, full_old, full_new = fixed
    assert core_old - core_new == sum(v for (_,g,_),v in measured.items() if g == 0)
    assert full_old - full_new == sum(v for (_,g,_),v in measured.items() if g == 1)
    assert (core_old, full_old) == (1767, 1817)
    assert full_new <= points[1250]["positive_deficit"]
    lo, hi, denom = bracket
    assert denom == 1000 and hi-lo == 1 and points[lo]["weight"] > isqrt(X) >= points[hi]["weight"]
    assert points[1151]["weight"] == 7879 and points[1250]["weight"] == 6975
    census = json.loads((CENSUS / "CENSUS.json").read_text(encoding="utf-8"))
    slack = [
        dict(x=r["x"], common_spares=max(r["same_cut"]["defect"], r["same_cut"]["reverse_defect"]),
             positive_defect=r["same_cut"]["defect"], absolute_unpaid=r["full"]["weight"],
             unit_weight_budget=r["full"]["budget"])
        for r in census["fresh"]
    ]
    output = dict(
        sha256=sha256(receipt.read_bytes()).hexdigest(),
        points=points, bracket=bracket, clusters=clusters, selected_transition=selected,
        frozen=dict(interior_demand=interior, full_demand=demand, interior_deficit_old=core_old,
                    interior_deficit_wide=core_new, full_deficit_old=full_old, full_deficit_wide=full_new),
        added_by_target_rank=[dict(group=g,rank=r,count=v) for (g,r),v in sorted(grouped.items())],
        added_high_interior_neighbors=high_witnesses,
        radius_1151_slot_census=slack,
    )
    (HERE / "TRANSITION.json").write_bytes((json.dumps(output, indent=2) + "\n").encode())
    print(output["frozen"], output["bracket"])
    print(output["added_by_target_rank"])
    print("Max k/isqrt(X)",max((r["common_spares"]/r["unit_weight_budget"],r["x"]) for r in slack))


if __name__ == "__main__":
    main()
