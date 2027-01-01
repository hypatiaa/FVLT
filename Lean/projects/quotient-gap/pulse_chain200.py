import pulse200 as p
from math import isqrt
p.a=p.sieve(isqrt(3*10**12))
print('n,h,pulses,W0,AA,2AE,EE,bill,cumulative_bill')
for n in [900,5000,10000,100000,1000000]:
    f=p.band(n)
    h=1
    total=0
    prev=None
    while True:
        _,_,m,k,w,b,c,d=p.test(n,f,h)
        bill=h*h*k
        if prev:
            assert abs(prev[0]-b)<=12*prev[1]+6*bill
        else:
            assert b==w
        total+=bill
        print(n,h,k,w,b,c,d,bill,total,sep=',')
        if k==0: break
        prev=b,bill
        h*=2
