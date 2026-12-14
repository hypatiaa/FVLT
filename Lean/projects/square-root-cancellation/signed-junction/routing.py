"""#2587. Python 3, no dependencies. See ROUTING.md for the proof and external bound."""
from math import gcd,prod,isqrt
from fractions import Fraction as Q
from functools import cache
if not __debug__: raise RuntimeError('Assertions required')
B=10**6; U=10**11; primes=(2,3,5,7,11,13)
D=[prod(p for j,p in enumerate(primes[2:]) if i>>j&1) for i in range(16)]
parent=[0]+[i^(1<<(i.bit_length()-1)) for i in range(1,16)]
mu=[1]*(B+1); sieve=bytearray([1])*(B+1)
for p in range(2,B+1):
 if sieve[p]:
  for q in range(p,B+1,p):mu[q]*=-1;sieve[q]=0
  for q in range(p*p,B+1,p*p):mu[q]=0
S=[0];T=[0];W=[0];N=[0];m=0
for t in range(1,B+1):
 m+=mu[t];assert m*m<=t
 S.append(max(S[-1],abs(m)))
 v=mu[t] if gcd(t,30030)==1 else 0
 T.append(T[-1]+v);N.append(N[-1]+abs(v));W.append(max(W[-1],abs(T[-1]-T[t//2])))
nb=[sum(1<<(i^j) for j in (0,1,2,4,8)) for i in range(16)]
unions={0}
for n in nb:unions |= {v|n for v in unions}
cuts=[([i for i in range(16) if not nb[i]&~n],[i for i in range(16) if n>>i&1]) for n in unions]
assert len(cuts)==1670
P=[0]*16;L=P.copy();index={d:i for i,d in enumerate(D)}
def update(q,sign):
 if not mu[q] or gcd(q,6)!=1:return False
 (P if mu[q]>0 else L)[index[gcd(q,5005)]]+=sign
 return True
def defect():
 s=[a-b for a,b in zip(P,L)];a=P.copy();b=L.copy()
 for i in range(15,0,-1):
  j=parent[i];s[j]+=s[i];a[j]-=max(0,-s[i]);b[j]-=max(0,s[i])
  if min(a[j],b[j])<0:break
 else:return 0
 return 2*(max(sum(P[i] for i in I)-sum(L[i] for i in J) for I,J in cuts)-max(0,sum(s0 for s0 in P)-sum(L)))
exc=[];g=0
for x in range(1,B+1):
 changed=update(x,1)
 if x%2==0:changed |= update(x//2,-1)
 if changed:g=defect()
 if g:exc.append((x,g,sum(P)-sum(L)))
assert (len(exc),max(e[1] for e in exc),exc[-1])==(4908,8,(10009,2,-25))
assert (1418,4,0) in exc
print('exact through',B,'exceptions',len(exc),'max defect',max(e[1] for e in exc),'last (X, defect, V)',exc[-1],flush=True)
A=[1]
for p in primes:
 for r in A: # include successive powers appended during this loop
  if r*p<=U:A.append(r*p)
A.sort();assert len(A)==len(set(A))
@cache
def F(t):
 total=0
 for r in A:
  if r>t:break
  v=t//r;total+=S[v] if v<=B else (v+2359)//2360
 return total
def bound(t):return W[t] if t<=B else F(t)+F(t//2)
l=B;count=0;slack=U
while l<=U:
 h=min(U,l+l//50);R=[bound(h//d) for d in D];ch=[0]*16
 for i in range(15,0,-1):ch[parent[i]]+=R[i]+ch[i]
 for i,d in enumerate(D):
  if not ch[i]:continue
  a=l//d;z=h//d
  if a<=B and z//2<=B:n=N[a]-N[z//2]
  else:
   assert a>B
   n=64*a//1000-128-isqrt(a)
  gap=n-R[i]-2*ch[i];assert gap>=0,(l,h,d,gap);slack=min(slack,gap)
 count+=1;l=h+1
print('intervals',count,'through',l-1,'minimum tested slack',slack)
assert prod(Q(10**6,10**6-isqrt(10**12//p)-1) for p in primes)<47
assert Q(5760,60060)-Q(1,32)>Q(64,1000)
assert U//5005>=4400**2
assert Q(3*1001,2*192*2360)+Q(81,4400)<Q(22,1000)
assert Q(64,1000)-Q(128,4400**2)-Q(1,4400)>Q(63,1000)
assert Q(22,1000)*(2*sum(Q(1,d) for d in D)-1)<Q(49,1000)
print('tail inequalities PASS')
