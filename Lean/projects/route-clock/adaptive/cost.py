import sys,json
from pathlib import Path
from collections import defaultdict,Counter
from itertools import permutations
from functools import lru_cache
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base))
from replay import enumerate_by_division,Q
groups=defaultdict(list)
for w,t in enumerate_by_division():groups[t[-1]].append(t)
cert=json.loads((base/"certificate.json").read_text())
def partitions(ts,i):
    g=defaultdict(list)
    for t in ts:g[t[i]].append(t)
    return [tuple(a) for a in g.values()]
def fixed(ts,J):
    if len(ts)<2:return 0
    if not J:return 10000
    return len(ts)+sum(fixed(g,J[1:]) for g in partitions(ts,J[0]))
@lru_cache(None)
def adaptive(ts,d):
    if len(ts)<2:return 0
    if d==0:return 10000
    return len(ts)+min(sum(adaptive(g,d-1) for g in partitions(ts,i)) for i in Q)
cost=Counter();gaps=[]
for f,group in groups.items():
    if len(group)==1:continue
    ts=tuple(group);d=cert[str(f)]['depth']
    a=adaptive(ts,d)
    b=min(fixed(ts,J) for J in permutations(Q,d))
    assert a<=b<=d*len(ts)
    if a<b:gaps.append((f,b,a))
    cost.update({'all':len(ts)*d,'ordered_stop':b,'adaptive_stop':a})
print('uniform routes, per-fibre minimum worst-case depth budget',cost,'adaptive advantage fibres',len(gaps),gaps[:5])
