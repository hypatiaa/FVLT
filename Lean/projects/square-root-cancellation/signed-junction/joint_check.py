"""Recalculate the joint table in KNOT.md independently of the separate dilations."""
from math import isqrt
import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
mu = np.ones(600001, dtype=np.int64)
prime = np.ones_like(mu, dtype=bool)
mu[0] = 0
for p in range(2,len(mu)):
    if prime[p]:
        mu[p::p] *= -1
        mu[p*p::p*p] = 0
        prime[p::p] = False
M = mu.cumsum()
mu[::2] = mu[::3] = 0
P = mu.cumsum()
i = np.arange(len(P))
V = P - P[i//2]
assert np.all(M == V - V[i//3])
x = i[12:200001]
s = np.sign((2*V[x]-V[2*x])*(3*V[x]-V[3*x]))
counts = [int((s==k).sum()) for k in (1,-1,0)]
assert counts == [167217,31279,1493]
print("M through 600000. Positive, negative, zero products",counts)
def C(n):
    return (n+5)//6 + (n+1)//6
def D(n):
    return C(n)-C(n//2)
def row(x):
    h = isqrt(3*x)
    indices = np.flatnonzero(mu[:h+1])
    totals = np.zeros(2,dtype=np.int64)
    short = diag = leaf = 0
    g = np.zeros(1<<(h-1).bit_length(),dtype=np.int64)
    for j,d in enumerate(indices):
        e = indices[j:]
        n = d*e
        w = mu[d]*mu[e]
        b = D(x//n)
        u = w*(D(2*x//n)-2*b)
        v = w*(D(3*x//n)-3*b)
        totals += [2*u.sum()-u[0],2*v.sum()-v[0]]
        z = u+v
        k = np.searchsorted(n,h,side="right")
        short += 2*z[:k].sum()-(z[0] if k else 0)
        diag += z[0] if not k else 0
        off = z[max(k,1):]
        g[d-1] = off.sum()
        leaf += off@off
    B0 = g@g-leaf
    pos = 0
    while len(g)>4:
        pos += max(0,2*(g[::2]@g[1::2]))
        g = g[::2]+g[1::2]
    assert short+diag+2*g.sum()==totals.sum()
    return [x,h,*totals,totals.sum(),short,diag,B0,pos,*g]
from pathlib import Path
import re
for line in Path(__file__).with_name("KNOT.md").read_text(encoding="utf8").splitlines():
    if re.match(r"^    [0-9]+ ",line):
        expected = list(map(int,re.findall(r"-?[0-9]+",line)))
        actual = row(expected[0])
        assert expected == actual, (expected, actual)
        print("PASS",*actual)
