from math import gcd,isqrt
for n in (899,900,901,1800):
    v=range(n+1+n%2,isqrt(3*n*n)+1,2)
    assert all(x%2 for x in v)
    ds=[b*d for b in v for d in v if b<d and gcd(b,d)==1]
    print(n,len(ds),sum(2*n*n%m==0 for m in ds))
    assert all(2*n*n%m for m in ds)
assert (2*900**2)%6==0 and (2*899**2)%6!=0
