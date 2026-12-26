from math import prod,isqrt
from itertools import combinations
from collections import Counter
ps=[p for p in range(17,501) if p!=19 and all(p%j for j in range(2,isqrt(p)+1))]
N=69489593039138203588312936371151999812428408730062192953
k=30
rows=[]
def visit(a,t,j):
 if not t:
  rows.append((prod(a),a))
  return
 while j+t<=len(ps) and prod(a)*prod(ps[j:j+t])<=N:
  visit(a+[ps[j]],t-1,j+1)
  j+=1
assert N//prod(ps[:k-1])<500
visit([],k,0)
rows.sort()
common=set.intersection(*(set(a) for _,a in rows))
print(len(rows),len(common),prod(common),N//prod(common))
for j,(n,a) in enumerate(rows):
 print(j,1 if n%5 in [1,4] else -1,sorted(set(a)-common),[i for i,(m,b) in enumerate(rows) if len(set(b)-set(a))==1 and ((m%5 in (1,4))!=(n%5 in (1,4)))])
