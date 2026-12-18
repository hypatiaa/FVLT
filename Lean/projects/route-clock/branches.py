"""Build all last-edge time sets with multiplicity, using integer arithmetic."""
from collections import Counter
from functools import cache
from itertools import combinations

@cache
def times(n):
    if n == 1:
        return Counter({0: 1})
    out = Counter()
    for branch in branches(n).values():
        out.update(branch)
    return out

def branches(n):
    return {p: Counter({t+n//p: c for t,c in times(n//p).items()})
            for p in (2,3,5,7,11,13) if n%p == 0}

for atom in (900,720,720720):
    table = times(atom)
    print(atom, "routes", sum(table.values()), "times", len(table))
    if atom == 720720:
        assert sum(table.values()) == 75600 and len(table) == 64480
        continue
    overlaps = []
    for n in range(2,atom+1):
        if atom%n:
            continue
        b = branches(n)
        for p,q in combinations(b,2):
            if atom == 900:
                assert min(b[p]) > max(b[q])
            for t in b[p].keys() & b[q].keys():
                overlaps.append((n,p,q,t))
    print("last prime, count, least time, greatest time")
    for p,c in branches(atom).items():
        print(p, sum(c.values()), min(c), max(c))
    print("intersections (room,p,q,time)", overlaps)
    assert overlaps == ([] if atom == 900 else [(720,2,3,471)])
