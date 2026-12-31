# Enclose the logarithmic moments with rational interval arithmetic.
from fractions import Fraction as F
def box(x):
    return x if isinstance(x,tuple) else (F(x),F(x))
def add(*xs):
    return tuple(map(sum,zip(*(box(x) for x in xs))))
def mul(x,y):
    v=[a*b for a in box(x) for b in box(y)]
    return min(v),max(v)
def neg(x):return mul(-1,x)
def div(x,y):
    a,b=box(y)
    assert a>0
    return mul(x,(1/b,1/a))
def ln(x):
    y=F(x-1,x+1)
    a=2*sum(y**(2*j+1)/(2*j+1) for j in range(18))
    return a,a+2*y**37/(37*(1-y*y))
L=div(ln(3),2)
b=ln(2)
a=add(ln(3),neg(b))
r=(F(1732050807568,10**12),F(1732050807569,10**12))
assert r[0]**2<3<r[1]**2
def times(p,q):
    s=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):s[i+j]=add(s[i+j],mul(x,y))
    return s
def evaluate(poly,x,ex):
    # integral of exp(t) polynomial by parts
    c=list(poly)
    for j in range(len(c)-2,-1,-1):c[j]=add(c[j],neg(mul(j+1,c[j+1])))
    v=0
    for d in reversed(c):v=add(d,mul(x,v))
    return mul(v,ex)
def piece(w,x,ex,y,ey):
    cube=times(w,times(w,w))
    forms=[w,times(w,[0,F(1,2)]),[add(u,neg(div(v,12))) for u,v in zip(times(w,[0,0,F(1,4)]),cube)]]
    return [add(evaluate(p,y,ey),neg(evaluate(p,x,ex))) for p in forms]
left=[0,1]
right=[mul(2,L),-1]
A,P,Q=[add(*z) for z in zip(piece(left,0,1,L,r),piece(right,L,r,mul(2,L),3),piece(left,a,F(3,2),L,r),piece(right,L,r,b,2))]
C=add(Q,neg(div(mul(P,P),A)))
assert F(-418,100000)<C[0]<=C[1]<F(-417,100000)
for v in [A,P,Q,C]: print(tuple(map(float,v)))
