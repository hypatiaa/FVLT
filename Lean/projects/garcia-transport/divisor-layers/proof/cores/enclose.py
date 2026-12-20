"""Independent integer enclosures for the unfiltered frozen blocks in the final band."""
from math import isqrt
from array import array
from collections import defaultdict
import json
X=2**24
D=2**80
sp=array("I",[0])*(X+1)
for q in range(2,isqrt(X)+1):
    if sp[q]:continue
    for a in range(q*q,X+1,q):
        if not sp[a]:sp[a]=q
def factor(a):
    v=a; den=1; sign=1; lo=X
    while v>1:
        q=sp[v] or v
        v//=q
        if v%q==0:return None
        lo=min(lo,q)
        sign=-sign
        den*=q+1
    return sign,den,lo,q
blocks=defaultdict(int); n=0
for a in range(X//2+1,X+1,2):
    if sp[a]<=19:continue
    f=factor(a)
    if f is None or f[3]**2>a:continue
    t=isqrt(a);b=t*t+t*(a>=t*t+t)
    blocks[b]+=f[0]*a*D//f[1]
    n+=1
assert n==156919 and len(blocks)==2400
# W and V floor each scaled term separately. Errors on any interval sum are in [0,X].
ends=sorted({u for b in blocks for u in (b//2,b-1)})
W=V=0; first=ends[0]+1; sums={}
for u in ends:
    for a in range(first|1,u+1,2):
        if a%3==0:continue
        f=factor(a)
        if f:
            W+=f[0]*a*D//f[1]; V+=f[0]*D//f[1]
    sums[u]=(W,V); first=u+1
neg=pos=0
L=U=A=B=0
for b,w in blocks.items():
    assert w+X<0
    l,h=sums[b//2],sums[b-1]
    x=h[0]-l[0];y=h[1]-l[1]
    low=2*x//b-y-X
    high=(2*(x+X)+b-1)//b-y
    assert low>0 or high<0
    neg+=high<0;pos+=low>0
    vals=[i*k for i in (w,w+X) for k in (low,high)]
    L+=min(vals);U+=max(vals);A+=min(map(abs,vals));B+=max(map(abs,vals))
assert 0<L<=U and 23435*B < L*100000 and U*100000 < 23436*A
print(json.dumps(dict(X=X,n=n,negative_weights=len(blocks),negative_cores=neg,positive_cores=pos,
    denominator=D*D,signed_interval=[L,U],absolute_interval=[A,B],retention_bounds=["0.23435","0.23436"]),indent=2))
