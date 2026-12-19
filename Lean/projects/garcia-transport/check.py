from math import gcd,comb
from itertools import combinations
from bisect import bisect_left
def run(n):
    y=0
    while (y+1)**3<=n:y+=1
    mu=[1]*(n+1)
    primes=set()
    for p in range(2,n+1):
        if mu[p]==1 and all(p%d for d in range(2,int(p**0.5)+1)):
            primes.add(p)
            for j in range(p,n+1,p):mu[j]*=-1
            for j in range(p*p,n+1,p*p):mu[j]=0
    band=[a for a in range(n//2+1,n+1) if gcd(a,6)==1 and mu[a]]
    def high(a,b):return max(a,b)//gcd(a,b)>y
    def wt(z):return 2*mu[z[0]]*mu[z[1]]
    for B in (100,n):
        mate={}
        # Deterministic nearest available opposite endpoint by reduced factor cap.
        # Filter on individual signs only. Never use H or its target.
        for a in band:
            if a in mate:continue
            b=min((b for b in band if b not in mate and mu[b]==-mu[a]
                   and max(a,b)//gcd(a,b)<=B),key=lambda b:(abs(a-b),b),default=None)
            if b:mate[a]=b;mate[b]=a
        rank={a:min(a,mate.get(a,a)) for a in band}
        signed=variation=unmatched=original=paired_signed=0
        total=matched=left=direct=leak=internal=free=change=0
        for a,b in combinations(band,2):
            if not high(a,b):continue
            total+=1
            direct+=wt((a,b))
            h=b//gcd(a,b)
            signed+=wt((a,b))*h
            original+=2*h
            if a not in mate and b not in mate:free+=1
            elif mate.get(a)==b:internal+=1
            else:
                x,z=(a,b) if a in mate and (b not in mate or rank[a]<rank[b]) else (b,a)
                v=mate[x]
                if high(v,z):
                    assert wt((v,z))==-wt((a,b))
                    matched+=1
                    if x<v:
                        delta=h-max(v,z)//gcd(v,z)
                        variation+=2*abs(delta)
                        paired_signed+=wt((a,b))*delta
                    change+=max(v,z)//gcd(v,z)!=b//gcd(a,b)
                    continue
                leak+=1
            left+=wt((a,b))
            unmatched+=2*h
            paired_signed+=wt((a,b))*h
        assert signed==paired_signed and abs(signed)<=unmatched+variation<=original
        k=len(band)-len(mate)
        locked=sum(a in primes and a>B for a in band)
        assert left==direct and free>=comb(locked,2) and matched+internal+free+leak==total
        assert leak<=comb(len(band),2)-total
        print(n,y,B,len(band),k,locked,total,matched,change,free,internal,leak,left,signed,unmatched,variation,original,sep=',',flush=True)
print('N,Y,cap,band,unmatched_vertices,locked_primes,high,paired,changed_height,free,internal,leak,H,height_sum,unmatched_cost,variation,raw_cost')
for n in (900,2700,8100,16200):run(n)

