"""Independent checks of the paper's one-based formulas and Eq. (19)."""
from fractions import Fraction as Q
from cmath import exp, pi
from random import Random
from itertools import product

rng = Random(261205861)


def phases(L, r, x, y):
    M = L**2
    I = range(1, r + 1)
    X = {j: x // M**(r-j) % M for j in I}
    Y = {i: y // M**(i-1) % M for i in I}
    p = sum(Q(Y[i]*X[i], M) for i in I)
    p += sum(Q(Y[i]*(X[i+1]//L), M*L) for i in range(1, r))
    d = sum((Q(Y[i]*(X[i+1]%L), M**2) for i in range(1, r)), Q(0))
    d += sum(Q(Y[i]*X[j], M**(j-i+1)) for i in I for j in I if j >= i+2)
    w = sum(Y[i]*X[j]*M**(i-j-1) for i in I for j in I if i > j)
    assert p + d + w == Q(x*y, M**r)
    return p, d, w


for L, r in [(2, 1), (2, 2), (2, 3), (3, 2), (4, 3), (2, 8)]:
    N = L**(2*r)
    cases = (list(product(range(N), repeat=2)) if N <= 81 else
             list(product([0, 1, L, N//2, N-1], repeat=2)) +
             [(rng.randrange(N), rng.randrange(N)) for _ in range(500)])
    wmax = max(phases(L, r, x, y)[2] for x, y in cases)
    print(f"L={L} r={r} N={N} exact pairs={len(cases)} max whole={wmax}")

for L, r in [(2, 1), (2, 2), (2, 3)]:
    N = L**(2*r)
    I = range(N)
    P, D = {}, {}
    A = {(u,v): complex(rng.random(), rng.random()) for u in I for v in I}
    for u, v in A:
        P[u,v], D[u,v], _ = phases(L, r, u, v)
    def e(t):
        return exp(2j*pi*float(t % 1))
    # Dictionary keys are (input, output). A[u,v] represents matrix entry A_{v,u}.
    c = sum(e(-P[u,v])*A[u,v] for u, v in A) / N**2
    points = list(A) if N <= 16 else rng.sample(list(A), 12)
    def error(x, y, sign):
        total = 0j
        for a,t in A:
            u, v = (x+a)%N, (y+sign*t)%N
            total += e(P[x,t]-P[a,v]+D[u,v]+D[x,t]-D[a,v])*A[u,v]
        return abs(total/N**2 - c*e(Q(x*y, N)))
    good = max(error(x,y,-1) for x,y in points)
    bad = max(error(x,y,1) for x,y in points)
    assert good < 1.e-12 and bad > 1.e-5
    print(f"N={N} entries={len(points)} max error={good:.3g} wrong sign={bad:.3g}")
