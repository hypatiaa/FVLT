from math import isqrt,gcd
for X in (10000,80000,70000000,81920000):
 count=0;T=0
 for a,b in [(266,209),(182,143)]:
  for r in range(X//a+1,X//b+1):
   if r>19 and gcd(r,30*91*209)==1 and all(r%d for d in range(2,isqrt(r)+1)):
    count+=1;T+=-1 if r%5 in (1,4) else 1
 print(X,count,T)
