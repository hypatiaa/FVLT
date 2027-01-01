"""Integer/rational certificate. No external dependencies. Run without -O."""
from fractions import Fraction as F
from math import isqrt
assert __debug__
D=10**30
def ln(x):
    z=(F(x)-1)/(F(x)+1)
    v=sum(2*z**j/j for j in range(1,161,2))
    assert 2*z**161/(161*(1-z*z)) < F(1,D)
    return int(v*D)
def mul(x,y):
    a,b=x;c,d=y
    return (a*c-b*d)//D,(a*d+b*c)//D
def turn(j):
    # j / D is the log frequency, advance by 1/1000
    z=F(j,1000*D)
    x=y=0
    a,b=F(1),F(0)
    for k in range(16):
        x+=a;y+=b
        a,b=-b*z/(k+1),a*z/(k+1)
    assert 2*(abs(a)+abs(b))<F(1,D)
    return int(D*x),int(D*y)
L=ln(3);A=ln(F(3,2))
steps=list(map(turn,[L,L//2,ln(2),A]))
v=[(3*D,0),(isqrt(3*D*D),0),(2*D,0),(3*D//2,0)]
M=10**10
for k in range(160001):
    (x,y),(r,s),(b,c),(a,d)=v
    u,w=mul((A,k*A//1000),(b-a,c-d))
    re=x-4*r+D+b+a+u
    im=y-4*s+c+d+w
    # floor of 10^6 times |computed numerator| / |1+it|^2
    m=isqrt(re*re+im*im)*10**12//(D*(10**6+k*k))
    if m<M:M=m;index=k
    v=[mul(x,y) for x,y in zip(v,steps)]
print('minimum grid lower bound in millionths',M,'at',index,'/1000')
assert M>=1000
