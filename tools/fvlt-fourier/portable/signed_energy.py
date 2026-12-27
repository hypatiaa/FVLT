"""Exact finite energies. All intervals are half open."""
import math
import re
from collections import defaultdict, Counter
from fractions import Fraction as Q


def require(test):
    if not test:
        raise ValueError("Invalid input or resource limit")


def integer(a, lo=0, hi=10**12):
    require(type(a) is int and lo <= a <= hi)
    return a


def rational(v):
    if type(v) is int:
        return Q(integer(v, -10**12))
    require(type(v) is str and re.fullmatch(r"-?[0-9]{1,12}(/[1-9][0-9]{0,8})?", v))
    return Q(v)


def label(x):
    if type(x) is int:
        return integer(x)
    if type(x) is list:
        require(len(x) <= 12)
        return [integer(i) for i in x]
    require(type(x) is str and re.fullmatch(r"[a-zA-Z0-9_:+-]{1,48}", x))
    return x


def encode(x):
    if isinstance(x, Q):
        return int(x) if x.denominator == 1 else str(x)
    if isinstance(x, list):
        return [encode(i) for i in x]
    if isinstance(x, dict):
        return {k: encode(v) for k, v in x.items()}
    return x


def factor(n):
    primes = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            primes.append(p)
            n //= p
            if n % p == 0:
                return None
        p += 1
    if n > 1:
        primes.append(n)
    return primes


def support(e):
    return factor(e) if math.gcd(e, 6) == 1 else None


def tree(values, start, detail):
    base = len(values)
    size = 1 << (base-1).bit_length()
    a = values + [0]*(size-base)
    first = sum(x*x for x in a)
    levels, nodes = [], []
    gain = loss = 0
    width = 1
    while len(a) > 1:
        parent = []
        plus = minus = 0
        for j in range(0, len(a), 2):
            l, r = a[j:j+2]
            t = 2*l*r
            plus += max(t, 0)
            minus += max(-t, 0)
            parent.append(l+r)
            if detail and j*width < base:
                lo = start+j*width
                nodes.append(dict(lo=lo, split=min(lo+width,start+base),
                                  hi=min(lo+2*width,start+base), partial=(j+2)*width>base,
                                  left=l,right=r,parent=l+r,childrenEnergy=l*l+r*r,
                                  parentEnergy=(l+r)**2,cross=t))
        gain += plus
        loss += minus
        width *= 2
        E = sum(x*x for x in parent)
        require(E == first+gain-loss)
        levels.append(dict(width=width,energy=E,gain=plus,loss=minus,
                           cross=plus-minus,cumulative=gain-loss))
        a = parent
    return dict(start=start,end=start+base,sum=a[0],energy=a[0]**2,diagonal=first,
                gain=gain,loss=loss,levels=levels,nodes=nodes,telescopes=True)


def cover(lo, hi):
    while lo < hi:
        step = 1 << ((hi-lo).bit_length()-1)
        if lo:
            step = min(step, lo & -lo)
        yield lo,lo+step
        lo += step


def transfer(intervals, prefix, detail):
    # A block shared by different rows must be billed at each occurrence.
    uses = defaultdict(lambda:[0,0,0])
    E = upper = 0
    rows = []
    for lo,hi,n,d in intervals:
        blocks = list(cover(lo,hi))
        costs = [prefix[b]-prefix[a] for a,b in blocks]
        s = prefix[hi]-prefix[lo]
        bound = n*len(blocks)*sum(c*c for c in costs)
        require(sum(costs)==s and n*s*s <= bound)
        E += n*s*s
        upper += bound
        for block in blocks:
            entry = uses[block]
            entry[0] += 1
            entry[1] += n
            entry[2] += n*len(blocks)
        if detail:
            rows.append(dict(row=d,lo=lo,hi=hi,n=n,sum=s,energy=n*s*s,bound=bound,
                        blocks=[[a,b,v] for (a,b),v in zip(blocks,costs)]))
    bill = sum(cost*(prefix[b]-prefix[a])**2 for (a,b),(_,_,cost) in uses.items())
    require(bill==upper)
    return dict(intervals=len(intervals),energy=E,transferBound=bill,slack=bill-E,
                maxMultiplicity=max((v[0] for v in uses.values()),default=0),
                uniqueBlocks=len(uses),rows=rows,
                multiplicities=[[a,b,*v] for (a,b),v in sorted(uses.items())] if detail else [],
                verified=True)


def clocks(x, row, detail):
    h = math.isqrt(3*integer(x,1,10**8))
    if row is not None:
        integer(row,1,h)
    require(h<=1024 or row is not None)
    mu = [0]*(h+1)
    primes = {}
    for e in range(1,h+1):
        ps = support(e)
        if ps is not None:
            primes[e] = ps
            mu[e] = (-1)**len(ps)
    prefix = [0]
    for v in mu:
        prefix.append(prefix[-1]+v)
    events, intervals, packets, supp = [], [], [], []
    energy = diagonal = 0
    weighted = defaultdict(lambda:[0,0])
    for d in ([row] if row else primes):
        if d not in primes:
            continue
        group = defaultdict(list)
        for e in range(max(d+1,h//d+1),h+1):
            if not mu[e]:
                continue
            n = 6*x//(d*e)
            if row:
                supp.append(e)
            if n<e:
                group[n].append(e)
        for n,es in group.items():
            lo = max(d+1,h//d+1,n+1,6*x//(d*(n+1))+1)
            hi = min(h,6*x//(d*n))+1
            s = sum(mu[e] for e in es)
            require(prefix[hi]-prefix[lo]==s and lo<=es[0]<=es[-1]<hi)
            m = len(es)
            energy += n*s*s
            diagonal += n*m
            intervals.append((lo,hi,n,d))
            require(len(intervals)<=50000)
            merges=tree([mu[e] for e in es],0,detail)
            for level in merges['levels']:
                acc=weighted[level['width']]
                acc[0]+=n*level['gain']
                acc[1]+=n*level['loss']
            if detail:
                require(len(events)+m<=512)
                reflection = mu[d]*(1 if n%72<36 else -1)
                packets.append(dict(d=d,n=n,m=m,s=s,component=reflection*s,
                    coordinate=min(n%72,71-n%72),energy=n*s*s,diagonal=n*m,
                    tree=merges))
                for e in es:
                    a=set(primes[e])
                    connected=any(sorted((len(a-b),len(b-a)))in ([1,2],[0,1])
                                  for b in (set(primes[f]) for f in es if f!=e))
                    events.append(dict(value=mu[e],weight=n,packet=f"{d}:{n}",
                        labels=dict(row=d,clock=n,endpoint=e,occupation=primes[e],
                                    exchange='other' if connected else 'isolated',
                                    rank=len(primes[e]),sign='positive' if mu[e]>0 else 'negative')))
    cost = transfer(intervals,prefix,detail)
    steps=[]
    current=diagonal
    for width,(gain,loss) in sorted(weighted.items()):
        current+=gain-loss
        steps.append(dict(width=width,gain=gain,loss=loss,cross=gain-loss,
                          energy=current,cumulative=current-diagonal))
    require(cost['energy']==energy==current)
    return dict(x=x,height=h,row=row,support=supp if row else None,packets=packets,
                weightedLevels=steps,telescopes=True,records=events,energy=energy,diagonal=diagonal,excess=energy-diagonal,
                positiveExcess=max(energy-diagonal,0),transfer=cost,detail=detail,
                scope="WindCap.S slow packets only. Full n weights. No uniform estimate.")


def energy(operation='series', **kw):
    """Exact signed dyadic merges, Mobius band controls or WindCap slow clocks. Request detail for records and blocks."""
    detail = kw.pop('detail',False)
    require(type(detail) is bool)
    if operation=='windcap':
        require(set(kw)<={'x','row'})
        return encode(clocks(kw['x'],kw.get('row'),detail))
    if operation=='band':
        require(set(kw)<={'Y','policy'})
        start = integer(kw['Y'],1,65536)
        policy = kw.get('policy','mobius')
        values = []
        require(policy in ('mobius','positive','alternating','zero','ones'))
        for e in range(start,2*start):
            ps = support(e)
            values.append(0 if ps is None else dict(mobius=(-1)**len(ps),positive=1,ones=1,
                          alternating=(-1)**e,zero=0)[policy])
        # Alternation across all integer sites is a separate control.
        if policy=='ones':
            values=[1]*start
        if policy=='alternating':
            values=[(-1)**e for e in range(start,2*start)]
    else:
        require(operation=='series' and set(kw)<={'values','start','labels','intervals'})
        start=integer(kw.get('start',0))
        raw=kw['values']
        require(type(raw) is list and 1<=len(raw)<=4096)
        values=list(map(rational,raw))
        require(math.lcm(*(v.denominator for v in values)).bit_length()<=192)
    require(not detail or len(values)<=512)
    result=tree(values,start,detail)
    if operation=='band':
        if detail:
            kw['labels']=[dict(endpoint=e,occupation=support(e) or [],active=int(support(e) is not None))
                          for e in range(start,2*start)]
        result.update(policy=policy,fourthRootFloor=math.isqrt(math.isqrt(start)))
    if 'intervals' in kw:
        require(len(kw['intervals'])<=128)
        prefix={start:0}
        for i,x in enumerate(values,start):
            prefix[i+1]=prefix[i]+x
        intervals=[]
        for a,b,n in kw['intervals']:
            require(start<=integer(a)<integer(b)<=start+len(values))
            intervals.append((a,b,integer(n,1),None))
        result['transfer']=transfer(intervals,prefix,detail)
    if detail or 'labels' in kw:
        labels=kw.get('labels',[{} for _ in values])
        require(len(labels)==len(values)<=512)
        result['records']=[dict(value=v,labels=tags(t)) for v,t in zip(values,labels)]
    return encode(result)


def tags(t):
    require(type(t) is dict and len(t)<=8)
    return {label(k):label(v) for k,v in t.items()}

