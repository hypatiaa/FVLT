"""Independent exact reference for energy-core.js: Python Fractions straight from the definitions
(S_B by the direct sum over k, not the increment route used in JS)."""
import json
from fractions import Fraction
from math import gcd
from sympy import mobius, primefactors

CASES = [(1, 1), (1, 2), (1, 10), (6, 12), (6, 100), (91, 300), (30, 500), (1, 700), (2, 1000), (91, 1000)]
Xmax = max(X for _, X in CASES)
mu = [0] + [int(mobius(n)) for n in range(1, Xmax + 1)]
M = [0] * (Xmax + 1)
for n in range(1, Xmax + 1): M[n] = M[n - 1] + mu[n]

def S(n, B): return sum((Fraction(M[n // k], k) for k in range(1, n + 1) if gcd(k, B) == 1), Fraction(0))
def j(r):
    v = Fraction(1)
    for p in primefactors(r): v *= 1 - Fraction(1, p * p)
    return v
out = []
for B, X in CASES:
    cache = {}
    def s(n):
        if n not in cache: cache[n] = S(n, B)
        return cache[n]
    E = sum((j(r) * s(X // r) ** 2 for r in range(1, X + 1) if gcd(r, B) == 1), Fraction(0))
    out.append({"B": B, "X": X, "M": M[X], "S": [str(s(X).numerator), str(s(X).denominator)],
                "E": [str(E.numerator), str(E.denominator)], "E_float": float(E)})
json.dump(out, open("reference_energy.json", "w"), indent=1)
print("cases", len(out))
