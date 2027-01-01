from itertools import product
from collections import Counter
assert __debug__
pts=[(x,y) for x,y in product(range(2),repeat=2) if (y*y+y-x**3)%2==0]
assert pts==[(0,0),(0,1)]
# In the affine ring x^3=y(y+1), functions x^m (x/y)^n.
def div(m,n):
    return (-2*m+n,m-2*n,m+n)
def rad(t):
    a,b,c=t
    return a+b+c,(b-c)%3
assert div(1,0)==(-2,1,1) and div(1,-1)==(-3,3,0)
assert div(0,1)==(1,-2,1)
for m,n in product(range(-100,101),repeat=2):
    a,b,c=div(m,n)
    assert rad((a,b,c))==(0,0)
    assert (c-b)//3==n and c-n==m
for i in range(2,10001):
    j=i%2
    k=(i-3*j)//2
    assert div(k+j,-j)==(-i,k+3*j,k)
assert all(rad((-1,b,1-b))!=(0,0) for b in (0,1))
print('PASS affine points, 40401 signed products, pole orders 2..10000, marked gap 1')
