#!/usr/bin/env python3
"""Verify saved policies and schedules against independently generated routes.
Do not call solve() or fixed() or trust summary.json. Uses exact integers only."""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import json
from replay import N, Q, enumerate_by_division, diffmask, exact_lower


def verify(path):
    cert=json.loads(Path(path).read_text())
    fs=defaultdict(list)
    for w,t in enumerate_by_division():
        fs[t[-1]].append((w,t))
    assert sum(map(len,fs.values()))==75600 and len(fs)==64480
    assert set(cert)=={str(f) for f,rs in fs.items() if len(rs)>1}
    hist=Counter(); hard=[]
    for f,rs in sorted(fs.items()):
        if len(rs)==1:
            hist[0]+=1
            continue
        ts=[t for w,t in sorted(rs)]
        c=cert[str(f)]; d=c['depth']; J=c['fixed']
        assert 1<=d<=3 and len(J)==d and len(set(J))==d and set(J)<=set(Q)
        # Each pair has some differing coordinate in the claimed fixed schedule.
        mask=sum(1<<i for i in J)
        assert all(diffmask(a,b)&mask for a,b in combinations(ts,2))
        # Check tree by following each route individually, not by solving a tree.
        paths=set(); edges=set(); leaves=set(); maxdepth=0
        for j,t in enumerate(ts):
            node=c['tree']; p=(); asked=set()
            while 'leaf' not in node:
                assert set(node)=={'q','children'}
                i=node['q']; assert i in Q and i not in asked
                asked.add(i); value=str(t[i]); paths.add(p)
                assert value in node['children']
                edges.add((p,value)); p+=((i,value),)
                node=node['children'][value]
            assert node=={'leaf':j} and p not in leaves
            leaves.add(p); maxdepth=max(maxdepth,len(p))
        # Reject extra unreachable branches or leaves.
        def audit(node,p=()):
            if 'leaf' in node:
                assert p in leaves
            else:
                assert p in paths
                for value,ch in node['children'].items():
                    assert (p,value) in edges
                    audit(ch,p+((node['q'],value),))
        audit(c['tree'])
        assert maxdepth==d
        # All depth-(d-1) trees fail, so both adaptive and fixed are optimal.
        assert not exact_lower(ts,d-1)
        hist[d]+=1
        if d==3: hard.append(f)
    assert hist=={0:54812,1:9333,2:334,3:1} and hard==[102321]
    print('PASS: saved certificate covers every ambiguous fibre; all tree paths, fixed signatures and lower budgets checked.')
    print('Independent certificate histogram:',dict(sorted(hist.items())))

if __name__=='__main__':
    import sys
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('certificate.json'))
