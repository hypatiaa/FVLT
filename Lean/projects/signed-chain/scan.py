from fractions import Fraction as F
from math import sqrt
from pathlib import Path
import json
exec(Path("chain_probe.py").read_text().split("from math import sqrt")[0])
def dot(u,v): return sum((x*y for x,y in zip(u,v)),F(0))
def sub(u,v,c=1): return [x-c*y for x,y in zip(u,v)]
def probe(x,h,n):
    A,L,K,O=zip(*(row(x<<i,h<<i) for i in range(n)))
    M=sub(L,K)
    E=dot(A,A)
    assert E>0
    B=E/8
    S=dot(A,M)
    a,m=A,M
    P=F(0)
    out=dict(x=x,h=h,n=n,actual=float(S/E),passes=S<=B)
    T=[i*k for i,k in enumerate(K)]
    if dot(K,K): T=sub(T,K,dot(T,K)/dot(K,K))
    assert not dot(K,T)
    for key,v in [('plain',[]),('count',K),('trend',T)]:
        Q=dot(v,v)
        if Q:
            ca,cm=dot(a,v)/Q,dot(m,v)/Q
            P+=ca*cm*Q
            a,m=sub(a,v,ca),sub(m,v,cm)
        U,V=dot(a,a),dot(m,m)
        assert S==P+dot(a,m) and (S-P)**2<=U*V
        safe=B>=P and (B-P)**2>=U*V
        if safe and V and B>P:
            s=(B-P)/V
            u=sub(sub(A,M,s),sub(a,m,s))
            cost=E+s*s*dot(M,M)-2*dot(sub(A,M,s),u)+dot(u,u)
            assert cost<=2*s*B and cost-2*s*S==dot(sub(a,m,s),sub(a,m,s))
        out[key]=[safe,float(P/E),sqrt(float(U*V/E**2))]
    assert not out['plain'][0] or out['count'][0]
    assert not out['count'][0] or out['trend'][0]
    assert not out['trend'][0] or S<=B
    return out
rows=[]
for n in (3,5,7,9):
    block=[probe(x,h,n) for x in range(16,129,4) for h in (2,4,8,16)]
    print(n,len(block),*[sum(r[k][0] for r in block) for k in ('plain','count','trend')],sum(r['passes'] for r in block))
    rows.extend(block)
extra=probe(7,2,3)
print(extra)
Path('scan.json').write_text(json.dumps(dict(grid=rows,extra=extra),indent=1))
