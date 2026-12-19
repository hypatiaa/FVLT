#!/usr/bin/env python3
"""Exact route-clock enumeration and independent certificate checker (stdlib only)."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import factorial, prod
import json
from pathlib import Path

P = (2,3,5,7,11,13)
N = 720720
MULT = (4,2,1,1,1,1)
Q = tuple(range(2,10))  # T0=0,T1=1,T10=final are already known.


def enumerate_routes():
    counts = list(MULT)
    def rec(word, x, times):
        if len(word) == sum(MULT):
            yield tuple(word), tuple(times)
            return
        for j,p in enumerate(P):
            if counts[j]:
                counts[j] -= 1
                yield from rec(word+[p], x*p, times+[times[-1]+x])
                counts[j] += 1
    yield from rec([],1,[0])


def enumerate_by_division(n=N, k=10):
    # Independent enumerator: remove the LAST prime and append its departure room.
    @lru_cache(None)
    def rec(n,k):
        if k == 0:
            return (((),(0,)),) if n == 1 else ()
        return tuple((w+(p,),t+(t[-1]+n//p,))
                     for p in P if n%p==0 for w,t in rec(n//p,k-1))
    return rec(n,k)


def fibres(rows):
    fs=defaultdict(list)
    for w,t in rows:
        fs[t[-1]].append((w,t))
    return {f:sorted(rs) for f,rs in sorted(fs.items())}


def split(ts, ids, i):
    d=defaultdict(list)
    for r in ids:
        d[ts[r][i]].append(r)
    return {v:tuple(a) for v,a in sorted(d.items())}


def solve(ts, ids=None, questions=Q):
    """Return optimal adaptive depth and a strategy. Questions may be reused,
    but non-splitting queries are skipped; all recursive states strictly shrink."""
    @lru_cache(None)
    def dp(s):
        if len(s)<=1:
            return 0, {'leaf':s[0]} if s else {'empty':True}
        best=(len(s)+1,None)
        for i in questions:
            b=split(ts,s,i)
            if len(b)<=1:
                continue
            children={v:dp(a) for v,a in b.items()}
            depth=1+max(d for d,_ in children.values())
            if depth<best[0]:
                best=(depth,{'q':i,'children':{str(v):tr for v,(_,tr) in children.items()}})
        if best[1] is None:
            raise ValueError('inseparable state')
        return best
    return dp(tuple(range(len(ts))) if ids is None else tuple(ids))


def fixed(ts):
    for k in range(len(Q)+1):
        for js in combinations(Q,k):
            if len({tuple(t[i] for i in js) for t in ts})==len(ts):
                return js
    raise ValueError('inseparable fibre')


def diffmask(a,b):
    return sum(1<<i for i in Q if a[i]!=b[i])


def exact_lower(ts, k, ids=None):
    """Independent budget game, using bitmasks for unresolved pairs at depth 1.
    True iff some legal tree of depth <= k exists. No minimax scoring or tree construction."""
    s=tuple(range(len(ts))) if ids is None else tuple(ids)
    if len(s)<=1: return True
    if k==0: return False
    if k==1:
        m=sum(1<<i for i in Q)
        for a,b in combinations(s,2):
            m &= diffmask(ts[a],ts[b])
        return bool(m)
    for i in Q:
        b=split(ts,s,i)
        if len(b)>1 and all(exact_lower(ts,k-1,a) for a in b.values()):
            return True
    return False


def verify_tree(ts, tree, ids=None):
    s=tuple(range(len(ts))) if ids is None else tuple(ids)
    if 'leaf' in tree:
        assert s==(tree['leaf'],)
        return 0
    assert tree['q'] in Q
    b=split(ts,s,tree['q'])
    assert len(b)>1
    assert set(tree['children'])=={str(v) for v in b}
    return 1+max(verify_tree(ts,tree['children'][str(v)],a) for v,a in b.items())


def main():
    rows=list(enumerate_routes())
    assert len(rows)==factorial(10)//(factorial(4)*factorial(2))==75600
    assert len(set(rows))==len(rows)
    assert sorted(rows)==sorted(enumerate_by_division())
    for w,t in rows:
        assert prod(w)==N and tuple(Counter(w)[p] for p in P)==MULT
        assert len(t)==11 and all(t[i+1]-t[i]==prod(w[:i]) for i in range(10))
        assert all(t[i]<prod(w[:i]) for i in range(11))
    fs=fibres(rows)
    hist=Counter(); fhist=Counter(); joint=Counter(); size=Counter(); worst=[]; gap=[]
    cert={}
    for f,rs in fs.items():
        ts=[t for w,t in rs]
        size[len(rs)]+=1
        a,tr=solve(ts); js=fixed(ts); b=len(js)
        assert verify_tree(ts,tr)==a
        assert exact_lower(ts,a) and (a==0 or not exact_lower(ts,a-1))
        assert a<=b
        hist[a]+=1; fhist[b]+=1; joint[a,b]+=1
        if a==3: worst.append(f)
        if a<b: gap.append(f)
        if len(rs)>1:
            cert[str(f)]={'depth':a,'tree':tr,'fixed':list(js)}
    assert hist=={0:54812,1:9333,2:334,3:1} and len(fs)==64480 and worst==[102321]
    print('routes',len(rows),'fibres',len(fs),'size histogram',dict(sorted(size.items())))
    print('adaptive',dict(sorted(hist.items())), 'final-dependent fixed',dict(sorted(fhist.items())))
    print('joint',dict(sorted(joint.items())),'strict gaps',len(gap),gap[:20])
    for f in sorted(set(worst+gap[:1])):
        rs=fs[f]; ts=[t for w,t in rs]
        print('F=',f,'routes:')
        for r,(w,t) in enumerate(rs): print(r,w,t)
        print('strategy',json.dumps(cert[str(f)]))
        for i in Q:
            print('q',i,'partition',split(ts,tuple(range(len(ts))),i))
        print('pair masks',[(a,b,[i for i in Q if ts[a][i]!=ts[b][i]]) for a,b in combinations(range(len(ts)),2)])
    out=Path(__file__).resolve().parent
    (out/'certificate.json').write_text(json.dumps(cert,sort_keys=True,separators=(',',':'))+'\n')
    (out/'summary.json').write_text(json.dumps({'routes':len(rows),'fibres':len(fs),'size':dict(size),'adaptive':dict(hist),'fixed':dict(fhist),'joint':{f'{a},{b}':v for (a,b),v in joint.items()},'hard':worst,'strict_gaps':gap},indent=2,sort_keys=True)+'\n')
    print('PASS: complete enumeration, all strategy replays and independent depth decisions')

if __name__=='__main__': main()
