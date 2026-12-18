"""Independent forward search over every prime step with product <= 2000."""
from collections import defaultdict
from math import prod
from itertools import combinations
from pathlib import Path
import json

limit = 3003
primes = [p for p in range(2, limit+1) if all(p%i for i in range(2,int(p**0.5)+1))]
times = [defaultdict(list) for _ in range(limit+1)]
times[1][0].append(())
for n in range(1,limit+1):
    for p in primes:
        if n*p > limit:
            break
        for t,paths in times[n].items():
            times[n*p][t+n].extend(r+(p,) for r in paths)
bad = []
for n in range(1,limit+1):
    assert times[n]
    pairs = [(t,a,b) for t,rs in times[n].items() for a,b in combinations(rs,2)]
    if any(n%d==0 for d in bad):
        assert pairs
    elif pairs:
        bad.append(n)
        for t,a,b in pairs:
            assert a[0]!=b[0] and a[-1]!=b[-1] and prod(a)==prod(b)==n
            assert all(sum(prod(r[:i]) for i in range(len(r)))==t for r in (a,b))
        print(n,len(pairs),pairs[0])
assert len([d for d in bad if d<=2000])==17
assert [d for d in bad if d%2]==[3003]
assert len(times[900])==90 and len(times[2700])==210
for d in range(2,901):
    if 900%d: continue
    by_last = defaultdict(list)
    for t,rs in times[d].items():
        for r in rs: by_last[r[-1]].append(t)
    for p,q in combinations(sorted(by_last),2):
        assert min(by_last[p])>max(by_last[q])
    if d==900:print("900 bands",[(p,min(ts),max(ts)) for p,ts in by_last.items()])
print('minimum obstructions',bad)
print('900',len(times[900]),sum(map(len,times[900].values())))

initial = [n for n in bad if n <= 2000]
for n in initial:
    factors = next(iter(times[n].values()))[0]
    assert n%6 == 0 or n%10 == 0
    assert sum(d for d in range(1,n) if n%d==0)>n
    assert any(factors.count(p)==1 for p in factors)
    assert 3 <= len(set(factors)) <= 4 and 4 <= len(factors) <= 7
for r,s in [((13,5,3,17),(3,5,17,13)), ((3,13,7,11),(7,11,3,13))]:
    assert prod(r)==prod(s) and sum(prod(r[:i]) for i in range(4))==sum(prod(s[:i]) for i in range(4))
print('PASS observed features of the 17 and both odd witnesses')
