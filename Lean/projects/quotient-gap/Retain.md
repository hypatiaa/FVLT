# The large prime and its cofactor

[Finite Lean lemmas](Retain.lean) · [Nucleus replay](Retain.log) · [Exact count](retain185.py) · [OneProduct](OneProduct.md) · [Common row](CommonRow.md)

**Hand result.** On a positive fraction of the actual squarefree sites, every factorization in OneProduct combines to the original sign. On another positive fraction it combines to zero. The surviving sites give a quadratic lower bound for the absolute cost even after the gcd cutoff. This rules out a saving by reducing the population alone. Their signed interference is open.

## An exact test at each endpoint

Let I=(n,√3 n], z indicate coprimality with six, f=μz, u_J its truncation through J, and b=δ−u_U*z with Dirichlet convolution. Let M=ceil(2√n), U=floor(n^(1/4)), and w be f above M and zero below or at M, plus the [OneProduct](OneProduct.md) ramp supported in (M,2M]. Write G=w*b.

For x=pk in I with p prime above 2M, we have k<M and p is unique. Every divisor of x above M is p times a divisor of k. The ramp vanishes at all of them. Since f(pj)=−f(j) for j dividing k, and f*z=δ,

    G(pk) = −(f*b)(k) = −(f−u_U)(k)
          = 0 if k≤U, and f(pk) if k>U.

This holds even at nonsquarefree sites. For U<m≤5U coprime to six, b(m)=f(m) since every proper divisor is at most U. When U<k≤5U, the only potentially nonzero short factor dividing k is k itself. For larger k the formula includes all signed representations. Treating them as independent physical sites would be incorrect.

## Size of the two sets

Use as denominator the population of squarefree integers coprime to six in I. With ρ=3/π² this is ρ(√3−1)n+O(√n), by the squarefree divisor expansion. More generally, for fixed 1/2≤a<b≤1, primes n^a<p≤n^b with p above 2√n contribute a fraction tending to log(b/a). Indeed count k in (n/p,√3 n/p] with weight |f(k)|. The main term is ρ(√3−1)n/p. The errors sum to O(√n ∑_{p≤n} p^(−1/2))=O(n/log n) by the usual prime counting upper bound and partial summation. The reciprocal prime sum tends to log(b/a) by the prime number theorem. Constant-factor changes at either prime boundary cost O(n/log n) sites, including primes in (n,√3 n]. The cofactor restriction k≤U changes from impossible to automatic across (n/U,√3 n/U], another such transition.

Therefore the limiting fractions are

    retained unchanged, p>2M and k>U     log(3/2)   ≈ 40.55%
    erased, p>2M and k≤U                 log(4/3)   ≈ 28.77%
    no prime above 2M                    1−log 2    ≈ 30.69%.

The last set has no asserted pointwise rule. The approach to these limits is slow. The direct convolution checks T and the ramp coefficient separately at every site with p>2M.

| n | eligible | erased | retained | retained + | retained − |
|---:|---:|---:|---:|---:|---:|
|4096|911|491|134|134|0|
|65536|14590|6808|3176|2629|547|
|1048576|233331|101719|57959|37708|20251|

## Why changing cutoffs cannot thin out the whole sum

Even if the cutoffs vary simultaneously over 2√n≤M≤n^a and 1≤U≤n^b, for fixed a>1/2, b>0 and a+b<1, every correction agrees with f at all eligible sites with

    2 n^a < p ≤ n^(1−b).

Indeed k>n^b and k<M. This single set has limiting fraction log((1−b)/a)>0. Every finite affine combination of the corrected vectors with total coefficient one preserves it, even for signed coefficients. The same holds on the common square for affine combinations of the product kernels G(x)G(y) before gating. For gcd gates with thresholds at least H tending to infinity, discard every pair with gcd>H. There are O(n²/H) such pairs by summing squared counts of multiples. On the remaining common square every gate passes and the original signs remain. Because K=1+1{3n²<2xy≤4n²} is at least one, the absolute cost **after** recombination is still Ω(n²). This lower bound makes no claim about the absolute value of the signed sum. It uses a subset of ordered entries and grants no matching capacity.

## Where the erased part goes

For the original fixed cutoffs write S for f restricted to p>2M,k≤U, and J=(G−f) restricted to sites with no prime above 2M. Then G−f=J−S pointwise. On every subinterval the difference of their sums is O(n^(3/4) log(2n)) by the two opposite length terms and the MU counting error in [CommonRow](CommonRow.md). Hence for any weights h on I,

    |B(h,J)−B(h,S)| ≪ ‖h‖₁ n^(3/4) log(2n).

The rank-one constant and moving strip both enter this comparison because each row is the sum of two interval indicators. Thus the erased signed data return through the lower-prime population. The full comparison with the gcd gate still costs O(n^(7/4) log^15(2n)), with at most 2 more from [SignedArc](SignedArc.md). A fixed saving still needs a signed estimate on the combined sum. No principal-window estimate, RH, GRH or original bound is assumed.

Lean checks the divisor equivalence, the sign calculation given the convolution inverse identity, and affine preservation. The application to arithmetic, density and transfer are hand arguments. The count script tests only the displayed finite scales.
