import math
M=1000000
mu=[1]*(M+1);rad=[1]*(M+1)
for p in range(2,M+1):
    if rad[p]!=1:continue
    for j in range(p,M+1,p):
        rad[j]*=p;mu[j]*=-1
    for j in range(p*p,M+1,p*p):mu[j]=0
def delta(i,h):
    if math.gcd(i,6)!=1 or mu[i]:return 0
    return (1 if rad[i]<=h else -1)*mu[rad[i]]
a=0;both=[0,0,0]
first=last=None
for n in range(4,M+1):
    h=math.isqrt(n)
    a+=delta(n,h)
    if n%2==0:a-=delta(n//2,h)
    if n==h*h and math.gcd(h,6)==1 and mu[h]:
        a+=sum(2*mu[h] for i in range((n//(2*h)+1)*h,n,h) if rad[i]==h)
    if n<900:continue
    both[(a>0)-(a<0)+1]+=1
    if a>0:
        first=first or (n,a)
        last=n,a
    if n in (900,1001,720720) or n%100000==0 or (first and n==first[0]):
        assert a==sum(delta(i,h) for i in range(n//2+1,n+1))
        print(n,a)
print('negative zero positive',both,'first and last positive',first,last)
