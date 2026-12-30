"""Independent finite strip check by trial division and ordered pairs."""
from math import gcd, isqrt


def mu(k):
    sign = 1
    for p in range(2, isqrt(k)+1):
        if k % p == 0:
            k //= p
            if k % p == 0:
                return 0
            sign *= -1
    return -sign if k > 1 else sign


def sites(n):
    return {k: mu(k) for k in range(n+1, isqrt(3*n*n)+1)
            if gcd(k, 6) == 1 and mu(k)}


def check(n, f):
    low = [x for x in f if 9*n < 8*x and 3*x*x < 4*n*n]
    high = [y for y in f if 3*n < 2*y and 27*y*y < 64*n*n]
    core = sorted(set(f) - set(low) - set(high))
    a, b, c = (sum(f[x] for x in group) for group in (low, high, core))
    def strip(x, y):
        return 3*n*n < 2*x*y <= 4*n*n
    direct = sum(f[x]*f[y]*(1+strip(x, y)) for x in f for y in f)
    cc = sum(f[x]*f[y] for x in core for y in core if strip(x, y))
    correction = 0
    for z in core:
        u = sum(f[y] for y in high if 3*y*z <= 6*n*n)
        l = sum(f[x] for x in low if 4*x*z <= 6*n*n)
        correction += f[z]*(u-l)
    assert direct == (a+b+c)**2 + cc + 2*a*b + 2*a*c + 2*correction
    return n, len(f), a, b, c, cc, correction, direct


if __name__ == '__main__':
    for n in range(1, 161):
        check(n, sites(n))
        # Include even and 3-divisible integers to hit rational thresholds.
        check(n, dict.fromkeys(range(n+1, isqrt(3*n*n)+1), 1))
    print('n D A B C stripCC correction W')
    for n in (40, 640, 900, 2000, 5000):
        print(*check(n, sites(n)))
