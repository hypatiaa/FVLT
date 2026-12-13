"""Small independent exhaustive checks using integer arithmetic only."""
from math import gcd, prod

families = singles = sliders = 0
for n in range(1, 17):
    P = [p for p in range(2,n+1) if n%p == 0 and
         all(p%i for i in range(2,p))]
    hits = {}
    for d in range(n):
        for k in range(n):
            offsets = {(d*s-k*s)%n for s in range(n)}
            assert offsets == set(range(0,n,gcd(d-k,n)))
            hits[d,k] = len(offsets)==n
            singles += 1
    for mask in range(1<<n):
        K = [k for k in range(n) if mask>>k&1]
        available = [set(range(p))-{k%p for k in K} for p in P]
        refs = [d for d in range(n) if all(hits[d,k] for k in K)]
        assert bool(refs) == all(available)
        assert any(refs) == (all(available) and
             (prod(P)<n or any(R-{0} for R in available)))
        families += 1
for q in range(1,65):
    n = 2*q
    for t in range(-32,33):
        offsets = {(240*t*s)%(240*n) for s in range(n)}
        for j in range(240):
            assert (n*j in offsets) == (n*j%(240*gcd(t,n))==0)
            sliders += 1
print(f'PASS {singles} speed pairs, {families} speed families, {sliders} slider cases')
print('Q=8, t2=3, integer ticks, reachable slider indices:')
print([j for j in range(240) if 16*j%240==0])
