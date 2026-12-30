"""Python 3.10+. Run python probe_check.py > probe.csv."""
from collections import Counter, defaultdict
from math import gcd, isqrt, prod
from bisect import bisect_right

def build(N):
    assert N>0
    lines=Counter(N//gcd(k,N) for k in range(N))
    levels,edges={},[]
    for d in sorted(lines):
        below=[a for a in levels if d%a==0]
        covers=[a for a in below if not any(a<b and b%a==0 for b in below)]
        levels[d]=max((levels[a]+1 for a in covers),default=0)
        for a in covers:
            assert levels[a]+1==levels[d]
            edges.append((a,d,d//a))
        assert lines[d]+sum(lines[a] for a in below)==d
    return lines,levels,edges

def read(levels,s):
    c={}
    for d in sorted(levels):
        c[d]=(d if s%d==0 else 0)-sum(c[a] for a in c if d%a==0)
    return c

def factors(d):
    p=2
    while p*p<=d:
        if d%p==0:
            q=1
            while d%p==0:
                d//=p
                q*=p
            yield p,q
        p+=1
    if d>1:
        yield d,d

def trace(d,s):
    return prod((q if s%q==0 else 0)-(q//p if s%(q//p)==0 else 0)
                for p,q in factors(d))

def examples():
    for N,num,links in [(900,27,54),(30030,64,192),(44100,81,216)]:
        lines,levels,edges=build(N)
        assert len(levels)==num and len(edges)==links
        R=prod(d for d in levels if levels[d]==1)
        for s in [0,1,2,R,N]:
            c=read(levels,s)
            assert all(c[d]==trace(d,s) for d in levels)
        if N==44100:
            assert levels[28]==levels[45]==3 and trace(28,R)==trace(45,R)==-12
            assert trace(28,2)!=trace(45,2)
        if N==900:
            layer=[d for d in levels if levels[d]==3]
            assert layer==[12,18,20,30,45,50,75]
            hits=[]
            for s in range(N):
                c=read(levels,s)
                assert all(c[d]==trace(d,s) for d in levels)
                if len({c[d] for d in layer})==7:
                    hits.append(s)
            assert len(hits)==15 and hits[0]==30
            assert [trace(d,R) for d in layer]==[-4,-3,-8,8,-12,-5,-10]

def band(n):
    D=[]
    mu={}
    group=defaultdict(list)
    primes=[]
    for d in range(n+1,isqrt(3*n*n)+1):
        if gcd(d,6)!=1:
            continue
        f=list(factors(d))
        if any(p!=q for p,q in f):
            continue
        D.append(d)
        mu[d]=(-1)**len(f)
        a=prod(p-1 for p,q in f)
        group[a].append(d)
        if a%4:
            assert len(f)==1 and d%4==3
            primes.append(d)
    pairs=[]
    for g in group.values():
        pairs.extend(zip([d for d in g if mu[d]==1],[d for d in g if mu[d]==-1]))
    used={x for pair in pairs for x in pair}
    assert len(used)==2*len(pairs) and used.isdisjoint(primes)
    pre=[0]
    for d in D:
        pre.append(pre[-1]+mu[d])
    def row(d):
        return pre[-1]+pre[bisect_right(D,2*n*n//d)]-pre[bisect_right(D,3*n*n//(2*d))]
    W=sum(mu[d]*row(d) for d in D)
    diff=sum(row(a)-row(b) for a,b in pairs)
    assert W==diff+sum(mu[d]*row(d) for d in D if d not in used)
    print(n,len(D),len(pairs),len(D)-len(used),len(primes),len(primes)**2,diff,W,sep=',')

if __name__=='__main__':
    examples()
    print('n,sites,disjoint_pairs,unmatched,protected_primes,protected_ordered_floor,paired_row_net,W')
    for n in [40,900,1000,10000,50000,100000,184020,200000,1000000]:
        band(n)
