"""Restricted Mobius row audit. Run python mixed_check.py > mixed.csv."""
from math import isqrt
from itertools import accumulate
from collections import Counter

x = 27916488675
H = isqrt(3*x)
mu = [1]*(H+1)
prime = bytearray([1])*(H+1)
for p in range(2,H+1):
    if prime[p]:
        for j in range(p,H+1,p):
            prime[j] = 0
            mu[j] *= -1
        for j in range(p*p,H+1,p*p):
            mu[j] = 0
for i in range(H+1):
    if i%2 == 0 or i%3 == 0:
        mu[i] = 0
P = list(accumulate(mu))

def scan(word):
    a=b=m=f=0
    for c in word:
        if c>=2:
            m+=1
            f+=2*a+8*b+5
        a+=c==1
        b+=c==2
    return a,b,m,f

print('x,d,mu,raw3,raw4,raw5,raw6,word,M,F,R,D,margin,signed_sum,Eplus,Eminus')
hist=Counter()
for d in range(H//2+1,H+1):
    if not mu[d]:
        continue
    packets={}
    last=H
    for k in range(2,6*x//(d*(d+1))+1):
        L=max(d,H//d,k,6*x//(d*(k+1)))
        U=min(H,6*x//(d*k))
        if U>L:
            assert d<=L<U<=last
            last=L
            packets[k]=P[U]-P[L]
    if list(packets)!=[3,4,5,6]:
        continue
    raw=list(packets.values())
    w=[sum(abs(z)>t for t in (16,32,64)) for z in raw]
    a,b,m,f=scan(w)
    r=scan(w[::-1])[3]
    extra=d in (165413,165419)
    if (m,f,r)!=(2,18,10) and not extra:
        continue
    delta=scan(w+[3])[3]-f
    decoded=m*(delta+5)-f-r
    assert (decoded,delta-decoded-5)==(8*b,2*a)
    name=''.join(map(str,w))
    if not extra:
        hist[name]+=1
    else:
        assert (mu[d],name,m,f,r,delta)==(1,'2132',3,35,33,23)
        assert sum(raw)==(1 if d==165413 else -1)
    s=mu[d]*sum(raw)
    plus,minus=(s+1)**2,(s-1)**2
    assert plus-minus==4*s
    print(x,d,mu[d],*raw,name,m,f,r,delta,a*a-4*b*b,s,plus,minus,sep=',')
assert hist=={'1133':83,'2300':13,'0023':21}
