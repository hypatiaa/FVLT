# How far does lane compensation persist?

[Finite Lean results](RealLift.lean) · [Nucleus replay](RealLift.log) · [Exact checks](lift154.py) · [PrimeReturn](PrimeReturn.md) · [PrimePack](PrimePack.md)

## Claim and scope

Use squarefree sites V coprime to six in (n,√3 n], signs μ and ordered kernel K(a,b)=1+1{3n² < 2ab ≤ 4n²}. Write [A,B] for the signed sum over A × B. Take the m primes p > 1957 in (n/1130,√3 n/1957] and the 252 squarefree r coprime to six in [1130,1957]. Put L={rp}, R=V minus L. These are unique addresses because p exceeds every cofactor. As in PrimePack, D=[L,L] lies between 48m² and 54m² and m ~ (√3/1957−1/1130)n/log n.

For some absolute δ,b > 0, uniformly for q=3·2^j, j≥1, q ≤ exp(δ√log n), and nonempty sets U,T of units modulo q, restrict the first site to U and the second to T. The hand estimate is

    [L_U,L_T]  [L_U,R_T]     D |U| |T|  /  1  −1                 \
    [R_U,L_T]  [R_U,R_T]  =  —————————  |          + O(e^(−b√log n)) |
                                φ(q)²    \ −1   1                 /

Errors are entrywise inside the common scale. This addresses physical residue masks. It gives no relative estimate after a signed combination annihilates the main term. Each ordered term belongs to one cell at a fixed level. Refinements repartition the same sites. No endpoint is spent as matching credit or counted as fresh capacity at later levels.

## Why this family allows a larger range

RealLift.lift lifts every a ≡ 1 mod 24 to a square modulo 24·2^k. If a=x²+Qh with x odd and h odd, replacing x by x+Q/2 flips the missing bit since x+Q/4 is odd. RealLift.factor then shows that a real character on units depends only on the residue modulo 24. Nonunits have value zero, and 6 and 12 already divide 24. Consequently the entire family of real Dirichlet characters as arithmetic functions is finite.

Use [McCurley's zero-free region as stated in Bordignon, Theorem 1.1](https://arxiv.org/pdf/1809.05226#page=1). The sole possible exception comes from a real nonprincipal character. Dirichlet nonvanishing at 1 for the finite list leaves a fixed neighborhood free of such zeros. Shrinking the absolute constant thus gives a zero-free width c/log(2q max(1,|t|)) for the family. This uses no hypothesis on the location of zeros beyond the unconditional classical region.

## Hand proof of the prefix input

Put H=exp(√log n), q≤H. For η=c₀/log(2qH) with sufficiently small c₀, the region σ≥1−5η up to height 2H is zero free. For nonprincipal characters, truncating at N=ceil((qH)²) costs O((1+|s|)q N^(−σ)) by periodic partial sums. Thus |L(s,χ)| is at most O(log(2qH)) there for bounded σ near one. For the principal character use ζ with the two Euler factors at 2 and 3 removed, including the integral correction N^(1−s)/(s−1) in truncation away from the pole.

Center disks at 1+2η+it, |t|≤H. On radius 6η the real part of an analytic logarithm is bounded above by O(log log(2qH)), and at the center the Euler product bounds its absolute value by log ζ(1+2η). Borel–Carathéodory on radius 4η and Cauchy's estimate on radius 3η give polylogarithmic bounds for 1/L and L′/L up to the shifted line 1−η. For the principal character near the pole, use the fixed nonvanishing analytic factor (s−1)L on a small disk, separating the simple pole of −L′/L. Elsewhere to the right the Euler product suffices.

Apply truncated Perron to 1/L and −L′/L at half-integers x comparable to n, starting at 1+1/log n with height H. For coefficients bounded by log(2k), the truncation error is O(n log^C n/H) by summing min(1,n/(H|x−k|)) near x and using absolute convergence outside [x/2,2x]. Horizontal integrals cost the same order. The shifted vertical integral costs O(n^(1−η) log^C n). The only residue is x for principal prime weights. Hence the twisted μ sums and the twisted von Mangoldt sums after main-term subtraction have error

    E = n exp(−c₁√log n)

up to absolute factors for some c₁>0. Orthogonality averages these errors over characters, so the absolute error per unit class stays O(E). Removing prime powers and partial summation on the fixed proportional prime interval give the same error for any subinterval's prime count relative to unrestricted count divided by φ(q). Clipping throughout uses endpoints comparable to n or empty intervals.

## Where the other factor of q comes from

Fix individual classes u,v first. There are O(n/q) possible outer sites in one class by RealLift.capacity. Each inner full lane uses total μ mass plus two signed clipped prefixes, costing O(E). Thus each full row or column sum of the two-by-two table costs O(nE/q).

For [L_u,L_v] fix r,s. Restrict p by rp ≡ u. For each such p the inner prime p′ with sp′ ≡ v ranges over the selected interval plus one product strip. Replacing its count by the unrestricted count divided by φ(q) costs O(E) for each of O(n/q) outer primes. Reverse summation and replace the remaining restricted count in the same way, now charging O(n) primes with a factor 1/φ(q)=3/q. Signs are fixed for each cofactor pair. Summing the fixed list gives D/φ(q)² + O(nE/q).

The other entries follow by subtraction as in RealLift.cell (clear denominators for integer use). Relative error is O(q log² n exp(−c₁√log n)). Choose δ < min(1,c₁/2) and absorb the logarithms. Summing the estimates over U × T preserves relative precision.

## Exact finite stress test

At n=3,390,000,000 the 21 selected primes give 5,292 distinct sites. Each row below partitions only D=22,198.

    q     cells    minimum    maximum    negative cells
    6         4       3719       7165          0
    12       16       −805       4494          3
    24       64      −1784       3934         29
    48      256      −2521       3819        106
    96     1024       −986       1538        495
    192    4096       −492        703       1909

The script checks symmetry, totals and square images through 24·2^12. There is no asserted numerical onset. Lean and leanchecker verified the finite lift, sign, counting and conditional error lemmas on Nucleus. The analytic deduction and Python checks are separate. No original bound, principal window, RH or GRH was assumed.

The leading matrix sums to zero. Even the full-population estimate O(n² exp(−c₁√log n)) from the prefix input is much larger than O(n). The unresolved step is joint signed control of the errors across the moving boundaries. Repeated subdivision alone cannot supply that saving.
