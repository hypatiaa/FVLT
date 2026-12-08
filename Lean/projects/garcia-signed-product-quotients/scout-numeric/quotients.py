"""Exact quotient counts and outward enclosures for the centered product sum."""

from argparse import ArgumentParser
from csv import writer
from decimal import Decimal
from fractions import Fraction
from math import isqrt

from measure import DECODE, mobius_bytes, trial_mobius


SCALE = 10**18
PEAK = 73_791_943
CUTOFFS = (73, 300_709, 30_922_618, 68_226_537, PEAK, 77_774_198, 10**8, 10**9)


def ceiling(n, d):
    return -((-n) // d)


def quotient_groups(n, lo, hi):
    hi = min(n, hi)
    while lo <= hi:
        q = n // lo
        right = min(hi, n // q)
        yield lo, right, q
        lo = right + 1


def enclosure(lower, upper):
    divisor = 10**10
    lower = lower // divisor
    upper = ceiling(upper, divisor)
    unit = Decimal(10**8)
    return f"[{Decimal(lower) / unit:.8f},{Decimal(upper) / unit:.8f}]"


def rounded(value):
    return value.numerator // value.denominator, ceiling(value.numerator, value.denominator)


def includes(lower, upper, value):
    return lower <= value <= upper


def compute(n):
    d = isqrt(n)
    mu = mobius_bytes(d)
    f = [DECODE[code] if a % 3 else 0 for a, code in enumerate(mu)]
    prefix = [0]
    low_prefix = [0]
    high_prefix = [0]
    for a in range(1, d + 1):
        prefix.append(prefix[-1] + f[a])
        low_prefix.append(low_prefix[-1] + f[a] * SCALE // a)
        high_prefix.append(high_prefix[-1] + ceiling(f[a] * SCALE, a))

    q_max = n // (d + 1)
    counts = [0] * (q_max + 1)
    reciprocal_lo = [0] * (q_max + 1)
    reciprocal_hi = [0] * (q_max + 1)
    small = [0] * (d + 1)
    for a in range(1, d + 1):
        sign = f[a]
        if not sign:
            continue
        for b in range(1, d // a + 1):
            small[a * b] += sign * f[b]
        for lo, hi, q in quotient_groups(n // a, d // a + 1, d):
            counts[q] += sign * (prefix[hi] - prefix[lo - 1])
            lower = low_prefix[hi] - low_prefix[lo - 1]
            upper = high_prefix[hi] - high_prefix[lo - 1]
            if sign < 0:
                lower, upper = -upper, -lower
            reciprocal_lo[q] += lower // a
            reciprocal_hi[q] += ceiling(upper, a)

    # Rational small-factor main and small-product contribution.
    harmonic = sum((Fraction(f[a], a) for a in range(1, d + 1) if f[a]), Fraction())
    main = Fraction(2 * n, 3) * harmonic**2
    small_full = sum(c * (n // m - n // (3*m)) for m, c in enumerate(small) if c)
    small_recip = sum((Fraction(c, m) for m, c in enumerate(small) if c), Fraction())
    small_centered = small_full - Fraction(2 * n, 3) * small_recip
    rows = []
    for q in range(1, q_max + 1):
        weight = q - q // 3
        floor = weight * counts[q]
        centered_lo = floor * SCALE - ceiling(2 * n * reciprocal_hi[q], 3)
        centered_hi = floor * SCALE - 2 * n * reciprocal_lo[q] // 3
        rows.append((q, counts[q], reciprocal_lo[q], reciprocal_hi[q], floor, centered_lo, centered_hi))

    # Reconcile against a different floor sum, grouped separately for X and X/3.
    def floor_weighted(m):
        return sum(q * (prefix[hi] - prefix[lo - 1])
                   for lo, hi, q in quotient_groups(m, 1, d))

    independent_floor = sum(f[a] * (floor_weighted(n // a) - floor_weighted(n // (3*a)))
                            for a in range(1, d + 1) if f[a])
    assert independent_floor == small_full + sum(row[4] for row in rows)
    combined = independent_floor - small_centered
    centered = combined - main
    assert includes(sum(row[5] for row in rows), sum(row[6] for row in rows), centered * SCALE)
    assert includes(sum(row[2] for row in rows), sum(row[3] for row in rows),
                    (harmonic**2 - small_recip) * SCALE)
    return rows, main, small_centered, combined, independent_floor, prefix[d]


def direct_check(n, rows):
    d = isqrt(n)
    exact = {}
    for a in range(1, d + 1):
        for b in range(1, d + 1):
            if a*b > d and a*b % 3:
                q = n // (a*b)
                sign = trial_mobius(a) * trial_mobius(b)
                count, recip = exact.get(q, (0, Fraction()))
                exact[q] = count + sign, recip + Fraction(sign, a*b)
    for q, count, lo, hi, _, center_lo, center_hi in rows:
        c, r = exact.get(q, (0, Fraction()))
        assert c == count
        assert includes(lo, hi, r * SCALE)
        center = (q - q//3) * c - Fraction(2*n, 3) * r
        assert includes(center_lo, center_hi, center * SCALE)
    direct_v = sum(trial_mobius(q) for q in range(n//2+1, n+1) if q%2 and q%3)
    return direct_v


def sum_bounds(rows):
    return sum(row[5] for row in rows), sum(row[6] for row in rows)


def absolute_bounds(rows):
    a_lo = a_hi = 0
    for *_, lo, hi in rows:
        a_lo += 0 if lo <= 0 <= hi else min(abs(lo), abs(hi))
        a_hi += max(abs(lo), abs(hi))
    return a_lo, a_hi


def report(n, rows, main, small, combined, floor, v_d):
    strongest = sorted(rows, key=lambda row: abs(row[5] + row[6]), reverse=True)[:4]
    strongest = [(q, enclosure(lo, hi)) for q, _, _, _, _, lo, hi in strongest]
    d = isqrt(n)
    q_max = len(rows)
    k = 1
    partial_lo, partial_hi = rounded(main * SCALE)
    bins = []
    while k <= q_max:
        end = min(q_max, 2*k-1)
        lo, hi = sum_bounds(rows[k-1:end])
        partial_lo += lo
        partial_hi += hi
        bins.append(f"{k}-{end}:{enclosure(lo, hi)}=>{enclosure(partial_lo, partial_hi)}")
        k *= 2
    print(f"X={n} D={d} V={2*v_d-floor} V(D)={v_d} Q={floor} q_max={q_max}", flush=True)
    print(f"  main={enclosure(*rounded(main*SCALE))} small={enclosure(*rounded(small*SCALE))} "
          f"combined={enclosure(*rounded(combined*SCALE))} grouped_abs={enclosure(*absolute_bounds(rows))} "
          f"floor_groups_abs={sum(abs(row[4]) for row in rows)}", flush=True)
    print(f"  strongest={strongest}", flush=True)
    split = (d+1)//2
    low, high = rows[:split-1], rows[split-1:]
    print(f"  q<{split} signed={enclosure(*sum_bounds(low))} abs={enclosure(*absolute_bounds(low))}; "
          f"q>={split} signed={enclosure(*sum_bounds(high))} abs={enclosure(*absolute_bounds(high))}", flush=True)
    residue = Fraction(sum((q % 3 - 1)*c for q,c,*_ in rows), 3)
    centered_motion = combined - main - residue
    print(f"  residue_centered={enclosure(*rounded(residue*SCALE))} "
          f"fractional_centered={enclosure(*rounded(centered_motion*SCALE))}", flush=True)
    print("  quotient bins signed=>main plus partial: " + " ".join(bins), flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("cutoffs", nargs="*", type=int, default=CUTOFFS)
    parser.add_argument("--peak-csv")
    args = parser.parse_args()
    for n in range(2, 161):
        rows, _, _, _, floor, vd = compute(n)
        assert direct_check(n, rows) == 2*vd-floor
    print(f"159 direct-pair/quotient cases PASS; reciprocal and centered intervals scaled by {SCALE}", flush=True)
    for n in args.cutoffs:
        out = compute(n)
        report(n, *out)
        if n == PEAK and args.peak_csv:
            with open(args.peak_csv, "w", newline="", encoding="utf-8") as stream:
                table = writer(stream)
                table.writerow(("q", "C_q", "R_lo_times_scale", "R_hi_times_scale", "floor", "centered_lo_times_scale", "centered_hi_times_scale"))
                table.writerows(out[0])


if __name__ == "__main__":
    main()
