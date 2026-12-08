"""Exact independent checks of the integer inversion and García's high-pair remainder."""

from argparse import ArgumentParser
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt


POS, NEG = 1, 2
DECODE = (0, 1, -1)
FLIP = bytes.maketrans(bytes((POS, NEG)), bytes((NEG, POS)))


def mobius_bytes(limit):
    prime = bytearray(b"\1") * (limit + 1)
    prime[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p * p :: p] = bytes((limit - p * p) // p + 1)
    mu = bytearray(b"\1") * (limit + 1)
    mu[0] = 0
    p = prime.find(b"\1", 2)
    while 0 < p <= limit // 2:
        mu[p::p] = mu[p::p].translate(FLIP)
        if p * p <= limit:
            mu[p * p :: p * p] = bytes((limit - p * p) // (p * p) + 1)
        p = prime.find(b"\1", p + 1)
    while p >= 0:
        mu[p] = NEG
        p = prime.find(b"\1", p + 1)
    return mu


def trial_mobius(n):
    sign = 1
    p = 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            sign = -sign
        p += 1
    return -sign if n > 1 else sign


def trial_factors(n):
    factors = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            factors.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        factors.append(n)
    return factors


def cube_root(x):
    low, high = 0, x + 1
    while high - low > 1:
        m = (low + high) // 2
        if m**3 <= x:
            low = m
        else:
            high = m
    return low


class ExactCounts:
    def __init__(self, mu):
        self.mu = mu
        self._square_terms = [(u, u * u, DECODE[mu[u]])
                              for u in range(1, isqrt(len(mu) - 1) + 1)
                              if gcd(u, 6) == 1 and mu[u]]

    @staticmethod
    @lru_cache(maxsize=None)
    def rad(n):
        return tuple(p for p in trial_factors(n) if p > 3)

    @staticmethod
    @lru_cache(maxsize=None)
    def sieve_params(factors):
        # All callers first remove primes 2 and 3 by explicit residue counting.
        divisor_terms = [(1, 1)]
        rad = 1
        for p in factors:
            rad *= p
            divisor_terms += [(p * d, -s) for d, s in divisor_terms]
        return rad, tuple(sorted(divisor_terms))

    @lru_cache(maxsize=80_000)
    def squarefree_count(self, limit, factors):
        rad, divisor_terms = self.sieve_params(factors)
        count = 0
        for u, square, sign in self._square_terms:
            if square > limit:
                break
            if gcd(u, rad) != 1:
                continue
            coprime = 0
            upper = limit // square
            for v, v_sign in divisor_terms:
                if v > upper:
                    break
                bound = upper // v
                # Number of positive integers <= bound in residues 1 and 5 mod 6.
                coprime += v_sign * ((bound + 5) // 6 + (bound + 1) // 6)
            count += sign * coprime
        return count

    def interval(self, x, ell, a, b):
        factors = self.rad(ell * a * b)
        return self.squarefree_count(x // (ell * b), factors) - self.squarefree_count(
            x // (2 * ell * a), factors
        )

    def band(self, x):
        lo = x // 2 + 1
        positive = negative = 0
        for residue in (1, 5):
            first = lo + (residue - lo) % 6
            values = self.mu[first : x + 1 : 6]
            positive += values.count(POS)
            negative += values.count(NEG)
        return positive - negative, positive + negative

    def ordinary_prefix(self, n):
        return self.mu.count(POS, 1, n + 1) - self.mu.count(NEG, 1, n + 1)

    def coprime_prefix_from_inverse(self, n):
        # Restore the ordinary prefixes from the two Euler factors at 2 and 3.
        total = 0
        two = 1
        while two <= n:
            h = two
            while h <= n:
                total += self.ordinary_prefix(n // h)
                h *= 3
            two *= 2
        return total

    def low_pairs(self, x, y):
        value = 0
        coefficient = Fraction(0)
        for b in range(1, y + 1):
            if not self.mu[b] or gcd(b, 6) != 1:
                continue
            for a in range(b // 2 + 1, b):
                if not self.mu[a] or gcd(a, 6 * b) != 1:
                    continue
                weight = 2 * DECODE[self.mu[a]] * DECODE[self.mu[b]]
                value += weight * self.interval(x, 1, a, b)
                density_times_pi_squared = Fraction(3)  # 6 * 2/3 * 3/4
                for p in self.rad(a * b):
                    density_times_pi_squared *= Fraction(p, p + 1)
                coefficient += weight * (Fraction(1, b) - Fraction(1, 2 * a)) * density_times_pi_squared
        return value, coefficient

    def trimmed_square_by_inversion(self, x, y):
        """Expand each trimmed square before summing squarefree d. Do not use the low rows."""
        ell_totals = {}
        for ell in range(1, y + 1):
            if not self.mu[ell] or gcd(ell, 6) != 1:
                continue
            z = y // ell
            subtotal = 0
            for b in range(1, z + 1):
                if not self.mu[b] or gcd(b, 6 * ell) != 1:
                    continue
                subtotal += self.interval(x, ell, b, b)
                for a in range(b // 2 + 1, b):
                    if not self.mu[a] or gcd(a, 6 * ell) != 1:
                        continue
                    # Here gcd(a,b) is unrestricted, unlike low_pairs.
                    subtotal += 2 * DECODE[self.mu[a]] * DECODE[self.mu[b]] * self.interval(x, ell, a, b)
            ell_totals[ell] = DECODE[self.mu[ell]] * subtotal
        total = sum(ell_totals.values())
        return total, ell_totals


def direct_small(x, y):
    band = [(q, trial_mobius(q)) for q in range(x // 2 + 1, x + 1) if gcd(q, 6) == 1]
    band = [(q, sign) for q, sign in band if sign]
    high = 0
    for j, (r, rs) in enumerate(band):
        for q, qs in band[:j]:
            if r // gcd(q, r) > y:
                high += 2 * qs * rs
    return sum(s for _, s in band), len(band), high


def check_inverse_small(counts):
    """Check the actual B=6 rational forward comb and its integer Mobius inverse."""
    limit = 160
    m = [counts.ordinary_prefix(n) for n in range(limit + 1)]
    v = [counts.band(n)[0] for n in range(limit + 1)]
    s = [sum((Fraction(m[n // k], k) for k in range(1, n + 1) if gcd(k, 6) == 1), Fraction(0))
         for n in range(limit + 1)]
    a = [sum((Fraction(v[n // k], k) for k in range(1, n + 1) if gcd(k, 6) == 1), Fraction(0))
         for n in range(limit + 1)]
    for n in range(1, limit + 1):
        inverse = sum((Fraction(DECODE[counts.mu[k]], k) * s[n // k]
                       for k in range(1, n + 1) if gcd(k, 6) == 1), Fraction(0))
        assert inverse == m[n], (n, inverse, m[n])
        band_inverse = sum((Fraction(DECODE[counts.mu[k]], k) * a[n // k]
                            for k in range(1, n + 1) if gcd(k, 6) == 1), Fraction(0))
        assert band_inverse == v[n], (n, band_inverse, v[n])
        scalar_sum = Fraction(0)
        q = n
        while q > 0:
            scalar_sum += s[q]
            q //= 3
        assert scalar_sum == a[n], (n, scalar_sum, a[n])
    return limit


def arctan_bounds(b, terms):
    partial = sum((Fraction((-1) ** j, (2 * j + 1) * b ** (2 * j + 1)) for j in range(terms)), Fraction(0))
    following = partial + Fraction((-1) ** terms, (2 * terms + 1) * b ** (2 * terms + 1))
    return min(partial, following), max(partial, following)


def center_interval(x, high, coefficient):
    # Rigorous rational enclosure of pi via Machin's alternating series.
    a_low, a_high = arctan_bounds(5, 20)
    b_low, b_high = arctan_bounds(239, 8)
    low_pi, high_pi = 16 * a_low - 4 * b_high, 16 * a_high - 4 * b_low
    values = (high + x * coefficient / low_pi**2, high + x * coefficient / high_pi**2)
    return min(values), max(values)


def output_enclosure(interval):
    scale = 10 ** 6
    lower, upper = interval
    left = lower.numerator * scale // lower.denominator
    right = -((-upper.numerator * scale) // upper.denominator)
    with localcontext() as ctx:
        ctx.prec = 30
        return f"{Decimal(left) / scale:.6f},{Decimal(right) / scale:.6f}"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("cutoffs", type=int, nargs="+", help="positive integer cutoffs, at least 160")
    args = parser.parse_args()
    if min(args.cutoffs) < 160:
        parser.error("cutoffs must be at least 160")
    mu = mobius_bytes(max(args.cutoffs))
    counts = ExactCounts(mu)
    print(f"Mobius table through {max(args.cutoffs)}", flush=True)
    for n in range(1, min(16_384, len(mu))):
        assert DECODE[mu[n]] == trial_mobius(n), n
    for i in range(1, 129):
        n = 1 + (i * 154_858_63) % (len(mu) - 1)
        assert DECODE[mu[n]] == trial_mobius(n), n
    for x in range(2, 161):
        y = cube_root(x)
        v, diag, h = direct_small(x, y)
        trim, _ = counts.trimmed_square_by_inversion(x, y)
        low, _ = counts.low_pairs(x, y)
        assert trim == diag + low == v * v - h, (x, y)
        assert counts.band(x) == (v, diag), x
    print(f"Trial Mobius and 159 direct high-pair checks passed; {check_inverse_small(counts)} exact cutoffs for both scalar inverses and the 3-adic sum", flush=True)
    print("X,Y,V,Q,L,H,singleton,other,ell1_trunc,ell_gt1_trunc,center_lo,center_hi", flush=True)
    for x in args.cutoffs:
        y = cube_root(x)
        assert 2 * y <= x
        v, diag = counts.band(x)
        assert counts.coprime_prefix_from_inverse(x) - counts.coprime_prefix_from_inverse(x // 2) == v, x
        low, coefficient = counts.low_pairs(x, y)
        trim, ell = counts.trimmed_square_by_inversion(x, y)
        assert trim == diag + low, (x, y, trim, diag + low)
        high = v * v - trim
        print(x, y, v, diag, low, high, v * v, -trim, ell[1], trim - ell[1],
              output_enclosure(center_interval(x, high, coefficient)), sep=",", flush=True)


if __name__ == "__main__":
    main()
