"""Exact physical strip. Integer thresholds. Python standard library only."""
from math import isqrt, gcd
from itertools import accumulate

def sieve(m):
    a = [1]*(m+1)
    a[0] = 0
    prime = bytearray([1])*(m+1)
    for p in range(2,m+1):
        if prime[p]:
            for i in range(p,m+1,p):
                a[i] *= -1
                prime[i] = 0
            for i in range(p*p,m+1,p*p):
                a[i] = 0
    return a

def Q(n,g,v):
    t = len(v)
    pref = list(accumulate(v,initial=0))
    lo = 3*n*n
    hi = 4*n*n
    def at(k):
        return pref[min(t,max(0,k-n))]
    return sum(x*(pref[-1]+at(hi//(2*i))-at(lo//(2*i)))
               for i,x in enumerate(g,n+1) if x)

def test(n,f,h):
    z = 0
    a = []
    for x in f:
        z += x
        if abs(z) >= h:
            a.append(z)
            z = 0
        else:
            a.append(0)
    e = [x-y for x,y in zip(f,a)]
    w,b,c,d = Q(n,f,f),Q(n,a,a),2*Q(n,a,e),Q(n,e,e)
    m = sum(map(abs,f))
    k = sum(bool(x) for x in a)
    assert k*h <= m and b+c+d == w and abs(w-b) <= 8*h*m
    assert c == 2*Q(n,e,a)
    if n <= 100:
        def brute(u,v):
            return sum(x*y*(1+(3*n*n < 2*i*j <= 4*n*n))
                       for i,x in enumerate(u,n+1) for j,y in enumerate(v,n+1))
        assert (w,b,c,d)==(brute(f,f),brute(a,a),2*brute(a,e),brute(e,e))
    return (n,h,m,k,w,b,c,d)

def band(n):
    return [a[i] if gcd(i,6)==1 else 0 for i in range(n+1,isqrt(3*n*n)+1)]
if __name__ == '__main__':
    sizes = [40,900,2000,5000,10000,100000,1000000]
    a = sieve(isqrt(3*max(sizes)**2))
    for n in range(1,101):
        for h in range(1,11):
            test(n,band(n),h)
    print('n,h,mass,pulses,W0,AA,2AE,EE')
    for n in sizes:
        f = band(n)
        for h in sorted({2,4,8,isqrt(isqrt(n)),isqrt(n)}):
            print(*test(n,f,h),sep=',')
