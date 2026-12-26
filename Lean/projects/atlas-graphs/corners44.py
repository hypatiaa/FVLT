from math import gcd,isqrt
from collections import Counter
X=10000
def live(n):
 return gcd(n,30)==1 and all(n%(d*d) for d in range(2,isqrt(n)+1))
def swap(n,p,q):
 if n%p==0 and n%q:return n//p*q
 if n%q==0 and n%p:return n//q*p
 return n
def a(n):return swap(n,7,11)
def b(n):return swap(n,13,19)
def w(n):return X//2<n<=X
def clip(f,n):return f(n) if w(f(n)) else n
pop=[n for n in range(X//2+1,X+1) if live(n)]
orbits=Counter()
for x in pop:
 assert a(b(x))==b(a(x))
 sq=tuple(sorted({x,a(x),b(x),a(b(x))}))
 fail=clip(a,clip(b,x))!=clip(b,clip(a,x))
 assert fail==(len(sq)==4 and sum(map(w,sq))==3)
 if fail:orbits[sq]+=1
print('live',len(pop),'failures',sum(orbits.values()),'distinct broken squares',len(orbits))
for s,count in sorted(orbits.items()):print(s,'missing',[v for v in s if not w(v)],'failures',count)
