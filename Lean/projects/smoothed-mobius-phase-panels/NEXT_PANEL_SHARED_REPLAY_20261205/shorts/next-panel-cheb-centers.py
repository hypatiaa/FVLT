"""Rational Chebyshev model for the next panel using the first moment table."""
import argparse
import json
from collections import defaultdict
from math import comb, factorial
from pathlib import Path

N = 691_008
TERMS = 46
KEEP = 23
ZERO = (0, 0)
ONE = (1, 0)


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def mul(a, b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def scale(a, r):
    return a[0]*r, a[1]*r


def l1(a):
    return abs(a[0])+abs(a[1])


def consecutive_cheb():
    a, b = [1], [-1, 100]
    yield a
    yield b
    for _ in range(2, KEEP):
        c = [0]*(len(b)+1)
        for k, v in enumerate(b):
            c[k] -= 2*v
            c[k+1] += 200*v
        for k, v in enumerate(a):
            c[k] -= v
        a, b = b, c
        yield b


def binomial_lanes(n):
    lanes = defaultdict(int)
    for k in range(n+1):
        lanes[abs(2*k-n)] += comb(n, k)
    return lanes


def coefficients(z, denominator):
    a = [ZERO]*TERMS
    e = ZERO
    base = 2*denominator
    common = base**(TERMS-1)*factorial(TERMS-1)
    zpower = ONE
    for n in range(TERMS):
        p = scale(zpower, base**(TERMS-1-n)*(factorial(TERMS-1)//factorial(n)))
        e = add(e, scale(p, 2**n))
        for j, v in binomial_lanes(n).items():
            a[j] = add(a[j], scale(p, v))
        zpower = mul(zpower, z)
    w = [ZERO]*KEEP
    for j, row in enumerate(consecutive_cheb()):
        for k, b in enumerate(row):
            w[k] = add(w[k], scale(mul(e, a[j]), b*factorial(k)*189**(KEEP-1-k)))
    return a, e, w, common


def round_rat(n, d):
    return (2*n+d)//(2*d)


def run(anchor_path, moment_path):
    anchors = json.loads(Path(anchor_path).read_text(encoding="utf-8"))
    moments = json.loads(Path(moment_path).read_text(encoding="utf-8"))
    A, M = int(anchors["anchor_scale"]), int(moments["scale"])
    out = {"sum_scale": 10**21, "kept_chebyshev_degrees": KEEP, "rows": []}
    for row in anchors["rows"]:
        sigma, time = map(int, row["anchor"])
        ds = sigma-(19*A//20)
        dt = time-(12000701331193*A//4)
        target = {"sample": row["sample"]}
        for side in ("direct", "reflected"):
            z = scale((ds if side == "direct" else -ds, dt), -27)
            a, e, w, common = coefficients(z, 4*A)
            weight_den = common**2 * 189**(KEEP-1)
            v = ZERO
            for k, wk in enumerate(w):
                moment = tuple(int(x["center"]) for x in moments[side][k])
                v = add(v, mul(moment, wk))
            target[side+"_sum"] = [str(round_rat(x*10**21, weight_den*M)) for x in v]
            target[side+"_moment_error"] = sum(map(l1, w))/(weight_den*10**17)
            target[side+"_chebyshev_error"] = N*l1(e)*sum(map(l1, a[KEEP:]))/common**2
        out["rows"].append(target)
    return out


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("anchors", type=Path)
    p.add_argument("moments", type=Path)
    args = p.parse_args()
    print(json.dumps(run(args.anchors, args.moments), indent=2))
