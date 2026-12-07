"""Quantitative diagnostic of psSurplus: V(X) = E_y(X) + U_y(X) + L_y(X).

Reproduces X = 73,791,943 (y = 31, 47, 97) and measures U_y(X), L_y(X),
U_y(X) + L_y(X), endpoint budget, and smooth-label parity imbalance across
multiple scales X and prime cutoffs y.
"""

from __future__ import annotations

import hashlib
import json
import math
import pathlib
from datetime import datetime, timezone
from itertools import accumulate
import numpy as np

OUT = pathlib.Path(__file__).resolve().parent


def primes_up_to(n: int) -> list[int]:
    if n < 2:
        return []
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(n) + 1):
        if sieve[p]:
            sieve[p * p : n + 1 : p] = b"\x00" * ((n - p * p) // p + 1)
    return [i for i in range(2, n + 1) if sieve[i]]


def decompose_cutoff(x: int, cutoffs: list[int]) -> dict:
    """Segmented exact factorization over (X//2, X] with independent endpoint pairing."""
    a_min = math.isqrt(x)
    if a_min * a_min < x:
        a_min += 1
    cap = x // a_min
    upper_budget = cap + (x // 2) // a_min
    three_halves_sqrt = 1.5 * math.sqrt(x)

    all_primes = primes_up_to(math.isqrt(x))
    max_y = max(cutoffs)

    # Segmented exact Mobius and smooth cores for all cutoffs simultaneously
    v_total = 0
    low_sums = {y: 0 for y in cutoffs}
    high_sums = {y: 0 for y in cutoffs}
    low_counts = {y: 0 for y in cutoffs}
    high_counts = {y: 0 for y in cutoffs}

    block = 1_000_000
    for lo in range(x // 2 + 1, x + 1, block):
        hi = min(x + 1, lo + block)
        nums = np.arange(lo, hi, dtype=np.int64)
        residue = nums.copy()
        mu = ((nums % 2 != 0) & (nums % 3 != 0)).astype(np.int8)
        cores = {y: np.ones(nums.size, dtype=np.int64) for y in cutoffs}
        for p in all_primes:
            first = (-lo) % p
            residue[first::p] //= p
            mu[first::p] *= -1
            first_sq = (-lo) % (p * p)
            mu[first_sq :: p * p] = 0
            if 5 <= p <= max_y:
                for y in cutoffs:
                    if p <= y:
                        cores[y][first::p] *= p
        mu[residue > 1] *= -1
        # If any smooth residue > y sits in residue (impossible when y <= sqrt(X) or if p > sqrt(X))
        v_total += int(mu.sum())
        nz = mu != 0
        for y in cutoffs:
            low_mask = nz & (cores[y] < a_min)
            high_mask = nz & (cores[y] >= a_min)
            low_sums[y] += int(mu[low_mask].sum())
            high_sums[y] += int(mu[high_mask].sum())
            low_counts[y] += int(low_mask.sum())
            high_counts[y] += int(high_mask.sum())

    # Independently build the large-label greedy opposite-sign pairing for each y
    rows = []
    for y in cutoffs:
        small_p = [p for p in all_primes if 5 <= p <= y]
        labels = [(1, 1)]
        for p in small_p:
            labels.extend([(a * p, -mu) for a, mu in labels if a * p <= x])
        large_labels = sorted((a, mu) for a, mu in labels if a >= a_min)

        n_large_pos = sum(1 for _, mu in large_labels if mu == 1)
        n_large_neg = sum(1 for _, mu in large_labels if mu == -1)

        # Rough Mobius table up to cap = floor(X / a_min)
        mob = [1] * (cap + 1)
        mob[0] = 0
        for p in primes_up_to(cap):
            for m in range(p, cap + 1, p):
                mob[m] *= -1 if p > y else 0
            for m in range(p * p, cap + 1, p * p):
                mob[m] = 0
        signed_pref = list(accumulate(mob))
        mass_pref = list(accumulate(abs(v) for v in mob))

        def block_val(a: int, sgn: int) -> tuple[int, int]:
            lo_q, hi_q = x // (2 * a), x // a
            return sgn * (signed_pref[hi_q] - signed_pref[lo_q]), mass_pref[hi_q] - mass_pref[lo_q]

        i = 0
        paired_count = 0
        interior_canceled = 0
        endpoint_signed = 0
        endpoint_mass = 0
        unpaired_large_signed = 0
        unpaired_label_count = 0

        while i < len(large_labels):
            a, s1 = large_labels[i]
            v1, n1 = block_val(a, s1)
            if i + 1 < len(large_labels) and large_labels[i + 1][1] == -s1:
                b, s2 = large_labels[i + 1]
                v2, n2 = block_val(b, s2)
                lo_q, hi_q = x // (2 * a), x // b
                inside = mass_pref[hi_q] - mass_pref[lo_q] if lo_q < hi_q else 0
                interior_canceled += inside
                endpoint_signed += v1 + v2
                endpoint_mass += n1 + n2 - 2 * inside
                paired_count += 1
                i += 2
            else:
                unpaired_large_signed += v1
                unpaired_label_count += 1
                i += 1

        # Exact assertions
        assert abs(endpoint_signed) <= endpoint_mass <= upper_budget <= three_halves_sqrt
        assert endpoint_signed + unpaired_large_signed == high_sums[y], (
            x, y, endpoint_signed + unpaired_large_signed, high_sums[y]
        )
        surplus = unpaired_large_signed + low_sums[y]
        assert endpoint_signed + surplus == v_total

        rows.append({
            "X": x,
            "y": y,
            "A_ceil_sqrt_X": a_min,
            "V_X": v_total,
            "endpoint_budget_upper": upper_budget,
            "three_halves_sqrt_X": round(three_halves_sqrt, 4),
            "large_labels_total": len(large_labels),
            "large_labels_pos": n_large_pos,
            "large_labels_neg": n_large_neg,
            "paired_label_count": paired_count,
            "unpaired_label_count": unpaired_label_count,
            "interior_pairs_canceled": interior_canceled,
            "endpoint_mass": endpoint_mass,
            "E_y_signed": endpoint_signed,
            "U_y_signed": unpaired_large_signed,
            "L_y_signed": low_sums[y],
            "surplus_U_plus_L": surplus,
            "abs_U_plus_abs_L": abs(unpaired_large_signed) + abs(low_sums[y]),
            "surplus_over_sqrt_X": round(surplus / math.sqrt(x), 6),
            "low_active_terms": low_counts[y],
            "high_active_terms": high_counts[y],
        })
    return {"X": x, "V_X": v_total, "rows": rows}


def main() -> None:
    experiments = [
        (100_000, [5, 13, 31, 47, 97]),
        (1_000_000, [5, 13, 31, 47, 97, 199]),
        (10_000_000, [5, 13, 31, 47, 97, 199]),
        (73_791_943, [5, 13, 31, 47, 97, 199, 503]),
    ]
    results = []
    for x, cutoffs in experiments:
        res = decompose_cutoff(x, cutoffs)
        results.append(res)
        print(f"=== X = {x:,} (V = {res['V_X']}) ===")
        for r in res["rows"]:
            print(
                f"  y={r['y']:>3d}: pairs={r['paired_label_count']:>5d} "
                f"unpaired_lbl={r['unpaired_label_count']:>5d} "
                f"| E={r['E_y_signed']:>+5d} (mass={r['endpoint_mass']:>4d}<={r['endpoint_budget_upper']}) "
                f"| U={r['U_y_signed']:>+8d}, L={r['L_y_signed']:>+8d} "
                f"| U+L={r['surplus_U_plus_L']:>+6d} (|U|+|L|={r['abs_U_plus_abs_L']:>7d}) "
                f"| (U+L)/sqrtX={r['surplus_over_sqrt_X']:>+.5f}"
            )

    lpb_sha = hashlib.sha256((OUT / "LargePairBoundary.lean").read_bytes()).hexdigest()
    payload = {
        "generated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "LargePairBoundary_sha256": lpb_sha,
        "experiments": results,
    }
    (OUT / "evidence.json").write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    print("Wrote evidence.json cleanly.")


if __name__ == "__main__":
    main()
