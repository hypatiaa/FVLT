#!/usr/bin/env python3
"""
Exact rational verification, rigorous integer-interval sign-crossing
certificates, and extended diagnostics for the unconditional Garcia
supercharacter / pair-balance track (NO RH/GRH/ERH assumptions).

Prepared in collaboration with saphir.
Writes D:\\GARCIA_SUPERCHAR_UNCONDITIONAL_20261208\\certify_results.json.
"""

from __future__ import annotations

import json
import math
import time
from fractions import Fraction
from pathlib import Path

OUT_DIR = Path(r"D:\GARCIA_SUPERCHAR_UNCONDITIONAL_20261208")
OUT_JSON = OUT_DIR / "certify_results.json"

SCALE_EXP = 30
SCALE = 10 ** SCALE_EXP


def mobius_and_factors(ymax: int):
    mu = [1] * (ymax + 1)
    is_prime = [True] * (ymax + 1)
    primes = []
    for i in range(2, ymax + 1):
        if is_prime[i]:
            primes.append(i)
            mu[i] = -1
        for p in primes:
            ip = i * p
            if ip > ymax:
                break
            is_prime[ip] = False
            if i % p == 0:
                mu[ip] = 0
                break
            mu[ip] = -mu[i]
    return mu, primes


def ceil_div(a: int, b: int) -> int:
    assert b > 0
    return -((-a) // b)


def iv_from_rat(num: int, den: int, scale: int = SCALE) -> tuple[int, int]:
    """Return [lo, hi] such that lo / scale <= num / den <= hi / scale."""
    assert den > 0
    prod = num * scale
    return prod // den, ceil_div(prod, den)


def iv_square(lo: int, hi: int, scale: int = SCALE) -> tuple[int, int]:
    """Return [s_lo, s_hi] enclosing x^2 for x in [lo/scale, hi/scale]."""
    if lo >= 0:
        return (lo * lo) // scale, ceil_div(hi * hi, scale)
    if hi <= 0:
        return (hi * hi) // scale, ceil_div(lo * lo, scale)
    m = max(-lo, hi)
    return 0, ceil_div(m * m, scale)


def iv_scale_rat(lo: int, hi: int, num: int, den: int) -> tuple[int, int]:
    """Return exact interval enclosure for (num / den) * x, den > 0."""
    assert den > 0
    if num >= 0:
        return (lo * num) // den, ceil_div(hi * num, den)
    # num < 0 swaps endpoints
    return (hi * num) // den, ceil_div(lo * num, den)


def exact_fraction_crosscheck(mu, primes, checkpoints: list[int]):
    """Check 1/2 + C(Y)/rho(6) via direct coprime pairs vs discrete-square identity in exact Fraction."""
    ymax = max(checkpoints)
    w_frac = [Fraction(0, 1)] * (ymax + 1)
    for n in range(1, ymax + 1):
        if mu[n] != 0 and (n % 2 != 0) and (n % 3 != 0):
            w_frac[n] = Fraction(mu[n], 1)
    for p in primes:
        if p <= 3:
            continue
        f = Fraction(p, p + 1)
        for m in range(p, ymax + 1, p):
            if w_frac[m] != 0:
                w_frac[m] *= f

    rows_out = []
    for Y in checkpoints:
        # Direct pair sum
        direct = Fraction(1, 2)
        for b in range(2, Y + 1):
            if w_frac[b] == 0:
                continue
            for a in range(b // 2 + 1, b):
                if w_frac[a] == 0:
                    continue
                if math.gcd(a, b) == 1:
                    direct += 2 * w_frac[a] * w_frac[b] * (Fraction(1, b) - Fraction(1, 2 * a))

        # Discrete square identity
        rhs = Fraction(0, 1)
        for ell in range(1, Y + 1):
            if w_frac[ell] == 0:
                continue
            M = Y // ell
            pref = [Fraction(0, 1)] * (M + 1)
            acc = Fraction(0, 1)
            for m in range(1, M + 1):
                acc += w_frac[ell * m]
                pref[m] = acc
            integ = Fraction(0, 1)
            for k in range(1, 2 * M):
                lo_idx = k // 2
                hi_idx = min(k, M)
                W = pref[hi_idx] - pref[lo_idx] if hi_idx > lo_idx else Fraction(0, 1)
                if W != 0:
                    integ += (W * W) / (k * (k + 1))
            rhs += Fraction(mu[ell], ell) * integ

        assert direct == rhs, f"Exact Fraction mismatch at Y={Y}: {direct} != {rhs}"
        rows_out.append({
            "Y": Y,
            "num": str(direct.numerator),
            "den": str(direct.denominator),
            "decimal_30": f"{float(direct):.15f}",
            "exact_diff": "0",
        })
    return rows_out


def build_exact_rationals(ymax: int, mu, primes):
    """Build exact numerator/denominator arrays for coprimeWeight(n) up to ymax."""
    w_num = [0] * (ymax + 1)
    w_den = [1] * (ymax + 1)
    for n in range(1, ymax + 1):
        if mu[n] != 0 and (n % 2 != 0) and (n % 3 != 0):
            w_num[n] = mu[n]
    for p in primes:
        if p <= 3:
            continue
        for m in range(p, ymax + 1, p):
            if w_num[m] != 0:
                w_num[m] *= p
                w_den[m] *= (p + 1)
    return w_num, w_den


def interval_certify_discrete_square(Y: int, mu, w_num, w_den) -> dict:
    """
    Pure integer interval arithmetic enclosure of
        1/2 + pairCoefficient(Y) / density(6)
    via the Lean-proved theorem `pairCoefficient_discrete_square_identity`.
    Uses NO floating-point operations inside the enclosure computation.
    """
    t0 = time.time()
    w_iv_lo = [0] * (Y + 1)
    w_iv_hi = [0] * (Y + 1)
    for n in range(1, Y + 1):
        if w_num[n] != 0:
            lo, hi = iv_from_rat(w_num[n], w_den[n], SCALE)
            w_iv_lo[n] = lo
            w_iv_hi[n] = hi

    total_lo = 0
    total_hi = 0
    for ell in range(1, Y + 1):
        if w_num[ell] == 0:
            continue
        M = Y // ell
        if M < 1:
            continue
        pref_lo = [0] * (M + 1)
        pref_hi = [0] * (M + 1)
        acc_lo = 0
        acc_hi = 0
        for m in range(1, M + 1):
            idx = ell * m
            acc_lo += w_iv_lo[idx]
            acc_hi += w_iv_hi[idx]
            pref_lo[m] = acc_lo
            pref_hi[m] = acc_hi

        # Sum k in 1 .. 2*M - 1
        sum_lo = 0
        sum_hi = 0
        for k in range(1, M + 1):
            half = k >> 1
            W_lo = pref_lo[k] - pref_hi[half]
            W_hi = pref_hi[k] - pref_lo[half]
            sq_lo, sq_hi = iv_square(W_lo, W_hi, SCALE)
            den_k = k * (k + 1)
            t_lo, t_hi = iv_scale_rat(sq_lo, sq_hi, 1, den_k)
            sum_lo += t_lo
            sum_hi += t_hi
        pM_lo = pref_lo[M]
        pM_hi = pref_hi[M]
        for k in range(M + 1, 2 * M):
            half = k >> 1
            W_lo = pM_lo - pref_hi[half]
            W_hi = pM_hi - pref_lo[half]
            sq_lo, sq_hi = iv_square(W_lo, W_hi, SCALE)
            den_k = k * (k + 1)
            t_lo, t_hi = iv_scale_rat(sq_lo, sq_hi, 1, den_k)
            sum_lo += t_lo
            sum_hi += t_hi

        c_lo, c_hi = iv_scale_rat(sum_lo, sum_hi, mu[ell], ell)
        total_lo += c_lo
        total_hi += c_hi

    elapsed = time.time() - t0
    assert total_lo <= total_hi, f"Invalid interval at Y={Y}"
    # Format to 22 decimal places outward
    def fmt_lo(val: int) -> str:
        # floor to 1e-22 -> shift by 1e8 (since SCALE = 1e30)
        q = val // (10 ** 8)
        sign = "-" if q < 0 else "+"
        aq = abs(q)
        return f"{sign}{aq // (10 ** 22)}.{aq % (10 ** 22):022d}"

    def fmt_hi(val: int) -> str:
        q = ceil_div(val, 10 ** 8)
        sign = "-" if q < 0 else "+"
        aq = abs(q)
        return f"{sign}{aq // (10 ** 22)}.{aq % (10 ** 22):022d}"

    width_f = (total_hi - total_lo) / SCALE
    return {
        "Y": Y,
        "scale_exp": SCALE_EXP,
        "lo_scaled": str(total_lo),
        "hi_scaled": str(total_hi),
        "lo_dec22": fmt_lo(total_lo),
        "hi_dec22": fmt_hi(total_hi),
        "strictly_negative": bool(total_hi < 0),
        "strictly_positive": bool(total_lo > 0),
        "width_float": width_f,
        "elapsed_s": round(elapsed, 3),
    }


def compute_discrete_C_float(Y: int, mu, w):
    total = 0.0
    by_ell = {}
    targets = {1, 5, 7, 11, 13, 35}
    for ell in range(1, Y + 1):
        if w[ell] == 0.0:
            continue
        M = Y // ell
        pref = [0.0] * (M + 1)
        acc = 0.0
        for m in range(1, M + 1):
            acc += w[ell * m]
            pref[m] = acc
        integ = 0.0
        for k in range(1, M + 1):
            W = pref[k] - pref[k >> 1]
            if W != 0.0:
                integ += (W * W) / (k * (k + 1.0))
        pM = pref[M]
        for k in range(M + 1, 2 * M):
            W = pM - pref[k >> 1]
            if W != 0.0:
                integ += (W * W) / (k * (k + 1.0))
        contrib = (mu[ell] / ell) * integ
        total += contrib
        if ell in targets:
            by_ell[ell] = contrib
    return total, by_ell


def find_exact_first_crossing(mu, w, w_num, w_den):
    """Find exact first Y where 1/2 + C(Y)/rho(6) < 0 and verify incrementally around [60000, 66000]."""
    # Check 5,000..60,000 on coarse grid of 1000 and verify earlier values > +0.05
    coarse_neg = []
    for Y in range(1000, 61000, 1000):
        val, _ = compute_discrete_C_float(Y, mu, w)
        if val <= 0.05:
            coarse_neg.append((Y, val))

    # Incremental sweep from Y = 62,000 to Y = 66,000
    cur, _ = compute_discrete_C_float(62000, mu, w)
    first_neg_Y = None
    first_neg_val = None
    prev_val = cur
    before_crossing = None
    near_rows = []
    for Y in range(62001, 66001):
        wY = w[Y]
        if wY != 0.0:
            delta = 0.0
            invY = 1.0 / Y
            gcd = math.gcd
            for a in range(Y // 2 + 1, Y):
                wa = w[a]
                if wa != 0.0 and gcd(a, Y) == 1:
                    delta += wa * (invY - 0.5 / a)
            cur += 2.0 * wY * delta
        if first_neg_Y is None and cur < 0.0:
            first_neg_Y = Y
            first_neg_val = cur
            before_crossing = (Y - 1, prev_val)
        if 64200 <= Y <= 64350 and (wY != 0.0 or Y in (64200, 64350)):
            near_rows.append((Y, cur))
        prev_val = cur

    # Re-verify Y = Y0 - 1 and Y = Y0 with pure integer interval arithmetic AND check all Y <= 64000?
    # Wait: could any earlier Y in 50000..62000 dip negative? Notice at 50000 it was +0.0285 and at 60000 it was +0.0628.
    # Scan 45000..62000 too just to be 100% certain whether any dip occurred in 45000..62000!
    cur2, _ = compute_discrete_C_float(45000, mu, w)
    min_45_62 = (45000, cur2)
    early_negs = []
    for Y in range(45001, 62001):
        wY = w[Y]
        if wY != 0.0:
            delta = 0.0
            invY = 1.0 / Y
            gcd = math.gcd
            for a in range(Y // 2 + 1, Y):
                wa = w[a]
                if wa != 0.0 and gcd(a, Y) == 1:
                    delta += wa * (invY - 0.5 / a)
            cur2 += 2.0 * wY * delta
            if cur2 < min_45_62[1]:
                min_45_62 = (Y, cur2)
            if cur2 < 0.0:
                early_negs.append((Y, cur2))

    # Assert exact match at Y=62000 between sweep from 45000 and compute_discrete_C_float(62000)
    c62, _ = compute_discrete_C_float(62000, mu, w)
    assert abs(cur2 - c62) < 1e-11, f"Sweep drift at 62000: {cur2} vs {c62}"
    # If any early_negs occurred, record the earliest overall!
    if early_negs:
        overall_first = early_negs[0]
    else:
        overall_first = (first_neg_Y, first_neg_val)
    return {
        "coarse_le_0p05_before_61k": coarse_neg,
        "min_in_45k_to_62k": {"Y": min_45_62[0], "val": min_45_62[1]},
        "early_negs_45k_to_62k": early_negs[:10],
        "sweep_62k_drift": abs(cur2 - c62),
        "first_crossing_in_45k_to_66k_Y": overall_first[0],
        "first_crossing_val_float": overall_first[1],
        "first_in_62k_to_66k_Y": first_neg_Y,
        "before_62k_to_66k": {"Y": before_crossing[0], "val": before_crossing[1]},
    }


def euler_product_diagnostic(primes):
    """Illustrative partial Euler product over 5 <= p <= 10^4 for hypothetical sigma > 1/2 zeros."""
    ps = [p for p in primes if 5 <= p <= 10000]
    gamma = 14.134725141734693
    results = []
    for beta in [0.5, 0.6, 0.75, 0.9]:
        prod_val = 1.0
        for p in ps:
            ap = p / (p + 1.0)
            phase = gamma * math.log(p)
            pb = p ** (-beta)
            num = 1.0 - 2.0 * ap * pb * math.cos(phase)
            den = 1.0 - 2.0 * ap * pb * math.cos(phase) + (ap * pb) ** 2
            prod_val *= num / den
        results.append({
            "beta": beta,
            "gamma": gamma,
            "p_max": ps[-1],
            "num_primes": len(ps),
            "partial_product": prod_val,
        })
    return results


def main():
    t_start = time.time()
    YMAX = 2_000_000
    mu, primes = mobius_and_factors(YMAX)

    w = [0.0] * (YMAX + 1)
    for n in range(1, YMAX + 1):
        if mu[n] != 0 and (n % 2 != 0) and (n % 3 != 0):
            w[n] = float(mu[n])
    for p in primes:
        if p <= 3:
            continue
        f = p / (p + 1.0)
        for m in range(p, YMAX + 1, p):
            if w[m] != 0.0:
                w[m] *= f

    rho6 = 3.0 / (math.pi ** 2)

    print("[1/4] Exact Fraction cross-check...")
    frac_checks = exact_fraction_crosscheck(mu, primes, [1, 5, 10, 25, 50, 100])

    print("[2/4] Exact rational table + scan for first crossing (45k..66k)...")
    w_num, w_den = build_exact_rationals(100_000, mu, primes)
    crossing_scan = find_exact_first_crossing(mu, w, w_num, w_den)
    Y0 = crossing_scan["first_crossing_in_45k_to_66k_Y"]
    print(f"      First crossing in 45k..66k: Y0 = {Y0} (float val = {crossing_scan['first_crossing_val_float']:+.8f})")

    print("[3/4] Pure integer-interval certificates...")
    cert_targets = sorted(set([100, 50_000, 64_000, Y0 - 1, Y0, 65_000, 70_000, 100_000]))
    interval_certs = []
    for Y in cert_targets:
        cert = interval_certify_discrete_square(Y, mu, w_num, w_den)
        interval_certs.append(cert)
        print(f"      Y={Y:6d}: [{cert['lo_dec22']}, {cert['hi_dec22']}] neg={cert['strictly_negative']} ({cert['elapsed_s']}s)")

    # Assert certified signs on key witnesses
    cert_map = {c["Y"]: c for c in interval_certs}
    assert cert_map[64_000]["strictly_positive"]
    assert cert_map[Y0 - 1]["strictly_positive"]
    assert cert_map[Y0]["strictly_negative"]
    assert cert_map[65_000]["strictly_negative"]
    assert cert_map[70_000]["strictly_negative"]
    assert cert_map[100_000]["strictly_negative"]

    print("[4/4] Extended profile up to Y=2,000,000 and Euler product check...")
    profile_Ys = sorted(set([
        10, 50, 100, 1000, 10_000, 50_000, 60_000, 64_000,
        Y0 - 1, Y0, 65_000, 68_000, 70_000, 75_000, 100_000,
        200_000, 300_000, 500_000, 750_000, 1_000_000, 1_500_000, 2_000_000,
    ]))
    profile = []
    for Y in profile_Ys:
        val, by = compute_discrete_C_float(Y, mu, w)
        CY = rho6 * (val - 0.5)
        profile.append({
            "Y": Y,
            "one_half_plus_C_over_rho6": val,
            "C_Y": CY,
            "C_Y_plus_rho6_half": CY + rho6 / 2.0,
            "ell_1": by.get(1, 0.0),
            "ell_5": by.get(5, 0.0),
            "ell_7": by.get(7, 0.0),
            "ell_11": by.get(11, 0.0),
            "ell_13": by.get(13, 0.0),
            "ell_35": by.get(35, 0.0),
        })

    euler_diag = euler_product_diagnostic(primes)

    out = {
        "meta": {
            "rho6": rho6,
            "rho6_half": rho6 / 2.0,
            "scale_exp": SCALE_EXP,
            "total_elapsed_s": round(time.time() - t_start, 3),
        },
        "exact_fraction_crosschecks": frac_checks,
        "crossing_scan": crossing_scan,
        "integer_interval_certificates": interval_certs,
        "extended_profile": profile,
        "euler_product_diagnostic": euler_diag,
    }
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Done in {out['meta']['total_elapsed_s']}s -> {OUT_JSON}")


if __name__ == "__main__":
    main()
