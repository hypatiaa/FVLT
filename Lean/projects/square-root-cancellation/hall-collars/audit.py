"""Recount the rank-6 collar deficiencies from Scout's arithmetic streams."""

from bisect import bisect_left
from collections import Counter, defaultdict
from pathlib import Path
from math import isqrt
import tarfile

ROOT = Path(__file__).resolve().parent


def near(x, a, b):
    small, large = sorted((a, b))
    numerator = 1151**2 * x
    residual = max(0, (large-small)*10**6 - numerator)
    return residual**2 <= 4*small*10**6*numerator


def allowed(p, n):
    return p == n or (p, n) in {(4, 2), (4, 6), (8, 6), (8, 10), (10, 8)}


def neighbors(x, ns, p):
    mid = bisect_left(ns, p)
    lo, hi = 0, mid
    while lo < hi:
        check = (lo + hi) // 2
        if near(x, ns[check], p):
            hi = check
        else:
            lo = check + 1
    left = lo
    lo, hi = mid, len(ns)
    while lo < hi:
        check = (lo + hi) // 2
        if near(x, ns[check], p):
            lo = check + 1
        else:
            hi = check
    return set(range(left, lo))


with tarfile.open(ROOT / "SCOUT_JOINT_CHARGE.tar.gz", "r:gz") as bundle:
    names = bundle.getnames()
    assert bundle.extractfile("joint.cpp").read() == (ROOT / "joint.cpp").read_bytes()
    table, collars = [], []
    fresh_details = Counter()
    for filename in sorted(n for n in names if n.endswith(".ledger")):
        x = int(filename.split(".")[0])
        profile_name = f"{x}.profile.tsv"
        assert bundle.extractfile(profile_name).read() == (ROOT / profile_name).read_bytes()
        rows = [line.split() for line in bundle.extractfile(filename).read().decode().splitlines()]
        joint, = (list(map(int, row[1:])) for row in rows if row[0] == "joint")
        _, cores, npos, nneg, net, interior, delta, allowance, pooled, c6, c8, other, cross = joint
        assert not pooled and not cross and npos == c6 + c8 + other
        pos = [list(map(int, row[2:])) for row in rows if row[0] == "selected_shell"]
        neg = [list(map(int, row[2:])) for row in rows if row[0] == "fresh_shell"]
        assert len(pos) == npos and len(neg) == nneg and npos - nneg == net and interior + net == delta
        assert len({q*r for q,r,*_ in neg}) == len(neg)
        rank6_reached = 0
        other_neighbors = set()
        rank6_taken_by_other = set()
        for a, b, rank, inside, mask, in_collar, deep in neg:
            incident = {k for q, r, k, zone, p in pos if allowed(k, rank) and near(x, q*r, a*b)}
            assert incident and mask == sum(1 << (k//2) for k in incident)
            if 6 in incident:
                assert rank == 6
                rank6_reached += 1
            if incident - {6}:
                other_neighbors.add(a*b)
                if rank == 6:
                    rank6_taken_by_other.add(a*b)
            fresh_details[x, rank, mask] += 1

        all_pos, all_neg, cr = defaultdict(list), [], []
        for row in bundle.extractfile(f"{x}.collars").read().decode().splitlines():
            kind, *values = row.split()
            values = list(map(int, values))
            if kind == "p6":
                zone, value = values
                all_pos[zone].append(value)
            elif kind == "n6":
                all_neg.extend(values)
            else:
                assert kind == "core" and values[0] == len(cr)
                cr.append(tuple(values[1:]))
        assert len(cr) == cores
        assert all_neg == sorted(set(all_neg))
        reached = set()
        other_mask = {i for i, q in enumerate(all_neg) if q in rank6_taken_by_other}
        assert len(other_mask) == len(rank6_taken_by_other)
        cap = cap_after_other = total6 = net6 = 0
        for zone, centers in sorted(all_pos.items()):
            reverse = zone % 2 == 1
            ordered = sorted(centers, reverse=reverse)
            worst = worst_after_other = 0
            previous = set()
            for i, p in enumerate(ordered, 1):
                hit = neighbors(x, all_neg, p)
                assert previous <= hit, (x, zone, p)
                worst = max(worst, i - len(hit))
                worst_after_other = max(worst_after_other, i - len(hit - other_mask))
                previous = hit
            assert not (reached & previous), (x, zone)
            reached.update(previous)
            cap += worst
            cap_after_other += worst_after_other
            chosen = [q*r for q, r, k, z, _ in pos if k == 6 and z == zone]
            assert set(chosen) <= set(centers)
            if chosen:
                last = min(chosen) if reverse else max(chosen)
                selected_net = len(chosen) - len(neighbors(x, all_neg, last))
            else:
                selected_net = 0
            total6 += len(chosen)
            net6 += selected_net
            collars.append((x,zone,len(ordered),worst,len(chosen),selected_net,worst_after_other))
        assert total6 == c6 and net6 == c6 - rank6_reached, (x, total6, net6)
        assert net <= cap + c8 + other
        other_charge = c8 + other - len(other_neighbors)
        assert net == other_charge + cap_after_other
        exclusive_other = len(other_neighbors) - len(reached & other_mask)
        signed_cap = cap + c8 + other - exclusive_other
        assert net <= signed_cap
        packing = (2*cores + 2) * (isqrt(x*1151**2 // 6000**2) + 1)
        table.append((x, cores, npos, nneg, net, c6, rank6_reached, c8, other, cap,
                      cap+c8+other, packing, interior, allowance,
                      len(other_neighbors), other_charge, cap_after_other, exclusive_other, signed_cap))

    def write(name, columns, values):
        (ROOT / name).write_text(columns + "\n" + "".join(
            "\t".join(map(str,row)) + "\n" for row in values), encoding="utf-8")

    write("joint-summary.tsv",
          "X\tcores\toutside\tfresh\tcharge\toutside6\tfresh_from6\toutside8\tother\tmax_collar6\tcap_for_saved_mix\tpacking\tinterior\tallowance\tother_neighbors\tother_charge\tmax_collar6_after_other\tother_exclusive\tsigned_cap",
          table)
    write("collar-prefixes.tsv", "X\tzone\tall_rank6\tmax_deficit\tselected_rank6\tselected_deficit\tmax_after_other", collars)
    details = [(x, rank, mask, n) for (x, rank, mask), n in sorted(fresh_details.items())]
    write("fresh-rank-masks.tsv", "X\tnegative_rank\tincident_rank_mask\tcount", details)
    for row in table:
        print(*row)
