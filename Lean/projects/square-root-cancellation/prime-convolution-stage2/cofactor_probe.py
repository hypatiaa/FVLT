#!/usr/bin/env python3
"""
Numerical probe for Stage 2:
  1. Verifies exact concordance of logBandSum(X) and -signedCofactorSum(X).
  2. Measures signed cancellation vs linear termwise sqrt(X/d) blowup (theorem bound >= X/12)
     and realized PNT prime-cofactor error sum sum_{d<=X, (d,6)=1} |mu(d)| * |E6(X/d) - E6(X/(2d))|
     where E6(Y) = psi6(Y) - Y.

Prepared by Vision seat (antigravity:vision) for saphir.
"""

from __future__ import annotations

import json
import math
import pathlib
import time


def build_tables(limit: int) -> tuple[bytearray, list[float], list[float], bytearray]:
    """
    Build sieve tables up to `limit`:
      - band_term[n]: 1 (0x01), -1 (encoded as 255 / 0xff via int8 view or signed helper), or 0
      - psi6[n]: cumulative sum_{1<=m<=n, (m,6)=1} Lambda(m)
      - abs_band_pref[n]: cumulative sum_{1<=d<=n} |bandTerm(d)|
    Wait: to minimize RAM at limit = 10^7, compute spf or direct sieves in arrays.
    """
    # Step 1: Sieve Moebius mu[0..limit] using bytearray (0->0, 1->1, 2->-1; store +1 shifted: 0=-1, 1=0, 2=+1)
    # Wait: uint8 encoding: mu_u8[n] in {0 (-1), 1 (0), 2 (+1)}
    is_comp = bytearray(limit + 1)
    mu_u8 = bytearray([2]) * (limit + 1)  # default +1
    mu_u8[0] = 1  # mu(0) = 0
    mu_u8[1] = 2  # mu(1) = +1
    primes: list[int] = []

    # First sieve primes up to limit with smallest prime factor is overkill in Python list;
    # instead use classic linear / Eratosthenes sieve for primes + mu + prime powers!
    # Eratosthenes up to limit: mark multiples for primes <= limit
    for p in range(2, limit + 1):
        if not is_comp[p]:
            primes.append(p)
            # flip sign for all multiples of p
            for m in range(p, limit + 1, p):
                is_comp[m] = 1
                v = mu_u8[m]
                if v == 2:
                    mu_u8[m] = 0
                elif v == 0:
                    mu_u8[m] = 2
            is_comp[p] = 0  # restore prime flag
            p2 = p * p
            if p2 <= limit:
                for m in range(p2, limit + 1, p2):
                    mu_u8[m] = 1  # 0

    # Step 2: band_u8[n] = mu(n) if gcd(n, 6) == 1 else 0 (encoded 0=-1, 1=0, 2=+1)
    band_u8 = bytearray(mu_u8)
    for m in range(0, limit + 1, 2):
        band_u8[m] = 1
    for m in range(0, limit + 1, 3):
        band_u8[m] = 1

    # Step 3: psi6_arr[Y] = sum_{1 <= m <= Y, (m,6)=1} Lambda(m)
    from array import array

    psi6 = array("d", [0.0]) * (limit + 1)
    for p in primes:
        if p == 2 or p == 3:
            continue
        lp = math.log(p)
        pk = p
        while pk <= limit:
            psi6[pk] += lp
            pk *= p
    acc = 0.0
    for m in range(1, limit + 1):
        acc += psi6[m]
        psi6[m] = acc

    return band_u8, primes, psi6, is_comp


def probe_scales(scales: list[int]) -> dict:
    t0 = time.time()
    max_x = max(scales)
    band_u8, primes, psi6, _ = build_tables(max_x)
    t_sieve = time.time() - t0

    # Precompute log(n) lookup or math.log on demand for band elements
    rows = []
    for X in scales:
        t_x0 = time.time()
        half = X // 2

        # 1. bandSum(X) and logBandSum(X)
        band_sum = 0
        log_band_sum = 0.0
        for n in range(half + 1, X + 1):
            b = band_u8[n] - 1
            if b != 0:
                band_sum += b
                log_band_sum += b * math.log(n)

        # 2. signedCofactorSum(X), termwise_sqrt_bound(X), realized_E6_abs_sum(X)
        signed_cofactor = 0.0
        termwise_sqrt_sum = 0.0
        realized_e6_abs_sum = 0.0
        coprime_squarefree_count = 0

        for d in range(1, X + 1):
            b = band_u8[d] - 1
            if b != 0:
                coprime_squarefree_count += 1
                a_idx = X // d
                b_idx = X // (2 * d)
                diff_psi = psi6[a_idx] - psi6[b_idx]
                signed_cofactor += b * diff_psi
                termwise_sqrt_sum += math.sqrt(X / d)
                e6_a = psi6[a_idx] - a_idx
                e6_b = psi6[b_idx] - b_idx
                realized_e6_abs_sum += abs(e6_a - e6_b)

        sqrt_x = math.sqrt(X)
        log_x = math.log(X)
        identity_abs_diff = abs(log_band_sum + signed_cofactor)

        rows.append(
            {
                "X": X,
                "sqrt_X": sqrt_x,
                "log_X": log_x,
                "band_sum": band_sum,
                "band_sum_over_sqrt_X": band_sum / sqrt_x,
                "log_band_sum": log_band_sum,
                "signed_cofactor_sum": signed_cofactor,
                "identity_abs_diff": identity_abs_diff,
                "signed_cofactor_over_sqrt_X_log_X": abs(signed_cofactor) / (sqrt_x * log_x),
                "coprime_squarefree_count": coprime_squarefree_count,
                "X_over_12": X / 12.0,
                "termwise_sqrt_cofactor_sum": termwise_sqrt_sum,
                "termwise_sqrt_over_X": termwise_sqrt_sum / X,
                "realized_E6_abs_sum": realized_e6_abs_sum,
                "realized_E6_abs_over_X": realized_e6_abs_sum / X,
                "elapsed_sec": round(time.time() - t_x0, 4),
            }
        )

    return {
        "max_X": max_x,
        "prime_count_up_to_max_X": len(primes),
        "sieve_build_sec": round(t_sieve, 4),
        "total_sec": round(time.time() - t0, 4),
        "scales": rows,
    }


def main() -> None:
    out_dir = pathlib.Path(__file__).resolve().parent
    scales = [1_000, 10_000, 100_000, 1_000_000, 10_000_000]
    evidence = probe_scales(scales)
    out_path = out_dir / "evidence.json"
    out_path.write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"Wrote {out_path} ({out_path.stat().st_size} bytes) in {evidence['total_sec']}s")
    for r in evidence["scales"]:
        print(
            f"X={r['X']:>10,d} | bandSum={r['band_sum']:>6d} | "
            f"ident_err={r['identity_abs_diff']:.2e} | "
            f"|S|/(sqrtX logX)={r['signed_cofactor_over_sqrt_X_log_X']:.4f} | "
            f"termSqrt/X={r['termwise_sqrt_over_X']:.4f} (>=1/12={1/12:.4f}) | "
            f"E6abs/X={r['realized_E6_abs_over_X']:.4f}"
        )


if __name__ == "__main__":
    main()
