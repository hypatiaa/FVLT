"""Screen the old moment disks at later circles using exact Gaussian integers.

The budget includes the propagated moment radii and the discarded Chebyshev
lanes. The small exponential Taylor remainder and the final target-center
rounding must still be added in a panel proof.
"""

import json
from fractions import Fraction
from math import comb, factorial
from pathlib import Path

TERMS = 46
N = 691_008
ZERO = (0, 0)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def mul(a, b):
    return a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0]


def scale(a, r):
    return a[0]*r, a[1]*r


def l1(a):
    return abs(a[0]) + abs(a[1])


def shifted_rows():
    a, b = [1], [-1, 100]
    yield a
    yield b
    for _ in range(2, TERMS):
        c = [0]*(len(b)+1)
        for k, v in enumerate(b):
            c[k] -= 2*v
            c[k+1] += 200*v
        for k, v in enumerate(a):
            c[k] -= v
        yield c
        a, b = b, c


def lane_sums():
    for n in range(TERMS):
        lanes = [0]*(n+1)
        for k in range(n+1):
            lanes[abs(2*k-n)] += comb(n, k)
        yield tuple((j, a) for j, a in enumerate(lanes) if a)


TABLE = tuple(shifted_rows())
LANES = tuple(lane_sums())
MOMENT_SCALES = tuple(factorial(k)*189**(TERMS-1-k) for k in range(TERMS))


def all_budgets(z, denominator):
    base = 2*denominator
    coeff_den = base**(TERMS-1)*factorial(TERMS-1)
    coeff, prefactor, zpower = [ZERO]*TERMS, ZERO, (1, 0)
    for n, lanes in enumerate(LANES):
        term = scale(zpower, base**(TERMS-1-n)*(factorial(TERMS-1)//factorial(n)))
        prefactor = add(prefactor, scale(term, 2**n))
        for j, weight in lanes:
            coeff[j] = add(coeff[j], scale(term, weight))
        zpower = mul(zpower, z)

    weights = [ZERO]*TERMS
    tail = sum(map(l1, coeff))
    denom = coeff_den**2 * 189**(TERMS-1) * 10**17
    tail_scale = N*l1(prefactor)*189**(TERMS-1)*10**17
    for degree, row in enumerate(TABLE):
        tail -= l1(coeff[degree])
        product = mul(prefactor, coeff[degree])
        for j, weight in enumerate(row):
            weights[j] = add(weights[j], scale(product, weight*MOMENT_SCALES[j]))
        numerator = sum(map(l1, weights)) + tail*tail_scale
        yield degree, numerator, denom


def screen(rows, scale_factor, shift, radius):
    center_real = 19*scale_factor//20
    center_imag = 12000701331193*scale_factor//4
    shift_num = shift*scale_factor
    ratio = radius/Fraction(27, 100)
    worst = {}
    for reflected in (False, True):
        for j, row in enumerate(rows):
            re, im = map(int, row["anchor"])
            d_re = (re-center_real)*ratio
            d_im = (im-center_imag)*ratio+shift_num
            d = d_re.denominator*d_im.denominator
            z = (-27*int(d_re*d)*(-1 if reflected else 1), -27*int(d_im*d))
            budgets = list(all_budgets(z, 4*scale_factor*d))
            deg, n, den = min(budgets, key=lambda t: t[1])
            for mode, value, k in (("fixed22", budgets[22][1], 22), ("adaptive", n, deg)):
                key = ("reflected" if reflected else "direct") + "_" + mode
                prev = worst.get(key)
                if prev is None or value*prev[3] > prev[2]*den:
                    worst[key] = (j, k, value, den)
    return {
        key: {"sample": j, "degree": k, "ceil_budget_times_10^15": (num*10**15+den-1)//den}
        for key, (j, k, num, den) in worst.items()
    }


if __name__ == "__main__":
    old = Path(__file__).resolve().parents[1] / "FIRST_PANEL_SHARED_REPLAY_20261205"
    first = json.loads((old / "PANEL_ANCHOR_REFERENCE.json").read_text(encoding="utf-8"))
    trials = [(Fraction(1,2), Fraction(27,100)), (Fraction(5,8), Fraction(20,100)),
              (Fraction(3,4), Fraction(18,100)), (Fraction(3,4), Fraction(27,100)),
              (Fraction(1), Fraction(27,100))]
    results = {}
    for shift, radius in trials:
        results[f"shift={shift}, radius={radius}"] = screen(
            first["rows"], int(first["anchor_scale"]), shift, radius)
    print(json.dumps(results, indent=2))
