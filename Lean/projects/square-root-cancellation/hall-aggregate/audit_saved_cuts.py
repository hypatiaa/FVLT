"""Join the saved Scout core ledgers to independent full-graph checkpoints."""

import csv
import json
from collections import defaultdict
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
JOINT = ROOT / "HALL_JOINT_CHARGE_20261206/joint-summary.tsv"
CORES = ROOT / "HALL_LONG_CORE_20261206/saved-cores.tsv"
POLICY = ROOT / "POLICY3_HALL_BEYOND250M_20261206"
POINTS = [POLICY / name for name in ("checkpoints.tsv", "tight-points.tsv")]


def table(path):
    with path.open(newline="", encoding="utf-8") as stream:
        yield from csv.DictReader(stream, delimiter="\t")


def overlap_regression():
    """Rebuild the two overlapping cores from the actual Möbius signs."""
    x = 3000

    def factor(n):
        primes = []
        for p in range(2, isqrt(n) + 1):
            while n % p == 0:
                primes.append(p)
                n //= p
        if n > 1:
            primes.append(n)
        return primes

    primes = {n: factor(n) for n in range(1, x + 1) if gcd(n, 6) == 1}
    signed = [(n, (-1) ** len(fs)) for n, fs in primes.items() if len(set(fs)) == len(fs)]
    positive, negative = [], []
    for (q, mq), (r, mr) in zip(signed[::2], signed[1::2]):
        if 2 * q > x and mq == mr:
            rank = len(primes[q]) + len(primes[r]) - 2 * len(primes[gcd(q, r)])
            (positive if mq > 0 else negative).append((q * r, rank, q, r))

    def core(left, right):
        return {p for p in positive if left <= p[0] <= right and p[1] in (2, 4, 6)}

    def edge(p, n):
        if p[1] != n[1] and (p[1], n[1]) not in ((4, 2), (4, 6), (8, 6), (8, 10), (10, 8)):
            return False
        a, b = sorted((p[0], n[0]))
        num, den = x * 1151**2, 1000000
        return max(0, (b - a) * den - num)**2 <= 4 * a * den * num

    a, b = core(3017165, 4915085), core(5377757, 6594623)
    na = {n for n in negative if any(edge(p, n) for p in a)}
    nb = {n for n in negative if any(edge(p, n) for p in b)}
    assert a.isdisjoint(b) and (len(a), len(b), len(na), len(nb)) == (22, 10, 23, 11)
    assert {n[2:] for n in na & nb} == {(2267, 2269)}
    deficit = len(a | b) - len(na | nb)
    assert deficit == -1
    return dict(cutoff=x, demand=len(a | b), distinct_neighbors=len(na | nb),
                shared=[2267, 2269], joint_deficit=deficit)


def main():
    cores = defaultdict(list)
    for row in table(CORES):
        cores[int(row["X"])].append(row)
    points = {}
    for path in POINTS:
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.startswith("point "):
                x, p, n, endpoint, matched, weight, budget, defect, allowance, *_ = map(
                    int, line.split()[1:]
                )
                point = (p, n, endpoint, matched, weight, budget, defect, allowance)
                assert points.setdefault(x, point) == point
    results = []
    paths = [JOINT, CORES, *POINTS]
    for row in table(JOINT):
        x = int(row["X"])
        p, n, endpoint, matched, weight, budget, defect, allowance = points[x]
        h_plus, h_minus = p - matched, n - matched
        assert len(cores[x]) == int(row["cores"])
        interior = sum(int(c["P_I"]) - int(c["N_I"]) for c in cores[x])
        assert interior == int(row["interior"])
        outside, fresh = int(row["outside"]), int(row["fresh"])
        assert outside - fresh == int(row["charge"])
        assert interior + outside - fresh == defect == h_plus
        assert min(h_plus, h_minus) >= 0
        assert budget == isqrt(x)
        assert weight == 2 * (h_plus + h_minus) + endpoint <= budget
        assert allowance == (budget - endpoint + 2 * (p - n)) // 4
        assert allowance == int(row["allowance"])
        high_fresh = sum(int(c["high_fresh"]) for c in cores[x])
        no_high_fresh = h_plus + high_fresh
        assert no_high_fresh > allowance
        replay_path = POLICY / (
            "first-competition.replay" if x == 250000001 else f"{x}.competition.replay"
        )
        replay = replay_path.read_text(encoding="utf-8").splitlines()
        paths.append(replay_path)
        ranks = [line.split() for line in replay if line.startswith("rank ")]
        rank4_charge = next(int(values[4]) for values in ranks if values[1] == "4")
        rank_sum = sum(int(values[4]) for values in ranks)
        assert rank_sum == h_plus
        results.append(
            dict(
                cutoff=x, cores=len(cores[x]), interior=interior, outside=outside, fresh=fresh,
                positive_defect=h_plus, negative_defect=h_minus, allowance=allowance,
                residual=weight, sqrt_budget=budget, high_fresh=high_fresh,
                without_high_fresh=no_high_fresh, rank4_charge=rank4_charge,
                other_rank_charge=rank_sum - rank4_charge,
            )
        )
    assert len(results) == 8 and sum(row["cores"] for row in results) == 28
    return dict(
        scope="Saved Scout artifacts only",
        overlap_regression=overlap_regression(),
        sha256={path.relative_to(ROOT).as_posix(): sha256(path.read_bytes()).hexdigest()
                for path in paths},
        checkpoints=results,
    )


if __name__ == "__main__":
    print(json.dumps(main(), indent=2))
