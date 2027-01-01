import pulse200 as p
from math import isqrt
from random import Random
p.a=p.sieve(isqrt(3*10**12))
print('n,h,signal,mass,pulses,net_squared,bonus,AA,2AE,EE,W0')
for n in [900,5000,10000,100000,1000000]:
    f=p.band(n)
    nz=[v for v in f if v]
    Random(n).shuffle(nz)
    it=iter(nz)
    sh=[next(it) if x else 0 for x in f]
    same=list(map(abs,f))
    for tag,g in [('actual',f),('shuffle',sh),('positive',same)]:
        for h in sorted({8,isqrt(isqrt(n)),isqrt(n)}):
            z=0
            times=[]
            sig=[]
            for i,x in enumerate(g,n+1):
                z+=x
                if abs(z)>=h:
                    assert abs(z)==h
                    times.append(i)
                    sig.append(z//h)
                    z=0
            from bisect import bisect_right
            from itertools import accumulate
            pref=list(accumulate(sig,initial=0))
            bonus=sum(s*(pref[bisect_right(times,2*n*n//i)]-pref[bisect_right(times,3*n*n//(2*i))])
                      for i,s in zip(times,sig))
            _,_,m,k,w,b,c,d=p.test(n,g,h)
            assert b==h*h*(sum(sig)**2+bonus)
            print(n,h,tag,m,k,sum(sig)**2,bonus,b,c,d,w,sep=',')
