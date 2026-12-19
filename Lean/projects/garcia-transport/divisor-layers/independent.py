from __future__ import annotations

import json
import math
import time
from fractions import Fraction
from pathlib import Path




SCALE_EXP = 12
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
        if ell in (1,7,9209,64463): print(Y,ell,c_lo,c_hi)
        total_lo += c_lo
        total_hi += c_hi


    return total_lo,total_hi
mu,pr=mobius_and_factors(64463)
num,den=build_exact_rationals(64463,mu,pr)
for y in [64462,64463]: print(y,interval_certify_discrete_square(y,mu,num,den))
