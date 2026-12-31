"""Floating-point diagnostic. Does not certify any numerical Lean input."""
from pathlib import Path
import numpy as np
import csv

N, T, K = 1800, 900, 900
d = np.arange(N+1)
mu = np.ones(N+1, dtype=int)
mu[0] = 0
primes = np.ones(N+1, dtype=bool)
for p in range(2,N+1):
    if primes[p]:
        primes[2*p::p] = False
        mu[p::p] *= -1
        mu[p*p::p*p] = 0
mass = np.cumsum(abs(mu))
chi = np.array([0,1,-1])[d%3]
logs = np.log(np.maximum(1,d))
out = []
for k in range(K+1):
    f = mu*np.exp(-1j*k*logs)
    values = abs(np.cumsum(np.array([f,f*chi]),axis=1))
    # Bisection sees only the two endpoint magnitudes in each channel.
    def test(A,M):
        todo = [(T+1,N)]
        seen = set()
        while todo:
            a,b = todo.pop()
            seen.update([a,b])
            if max(values[:,a]) > M*a or max(values[:,b]) > M*b:
                return -1
            if b-a > 1 and max(values[:,a]+values[:,b])+A[b]-A[a] > 2*M*(a+1):
                c = (a+b)//2
                todo.extend([(a,c),(c,b)])
        return len(seen)
    for M in (.05,.10,.15):
        counts = [test(A,M) for A in [d,mass]]
        full = (values[:,T+1:]/d[T+1:]).max()
        assert all((c>0)==(full<=M) for c in counts)
        out.append([k,M,format(full,'.10f'),*counts])
with Path(__file__).with_name('mesh110.csv').open('w',newline='') as stream:
    writer = csv.writer(stream,lineterminator='\n')
    writer.writerow(['frequency','slope','full_max','unit_sites','squarefree_sites'])
    writer.writerows(out)
for M in (.05,.10,.15):
    group = [row for row in out if row[1]==M]
    valid = [row for row in group if row[3]>0]
    print(M,len(valid),max((row[2],row[0]) for row in group),
          [sum(row[i] for row in valid) for i in [3,4]],len(valid)*(N-T))
