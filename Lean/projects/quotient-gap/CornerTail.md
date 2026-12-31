# The logarithmic band already recovers ordinary Möbius cancellation

Hand proof for review. This revises the assessment in [ProductArc](ProductArc.md). The narrow test is equivalent, at the level of existence of a fixed saving, to a power saving for ordinary Möbius prefixes. No saving is assumed for the original sum and neither of the equivalent estimates is proved here.

Write f(a)=μ(a) when (a,6)=1 and zero otherwise. For n<a,b≤√3 n put u=ab/n², K(u)=1+1{3/2<u≤2} and z=exp(i(log u/(4 log 3)−1/8)). Write W_k(n) for the ordered sum of f(a)f(b)K(u)z^k.

**Equivalent statements**

1. For some fixed 0<d<1 and all sufficiently large n, with m=ceil(d log n / log 18),

       max_{m≤k≤2m} |W_k(n)| ≪ n^(2−d).

2. For some fixed e>0, |Σ_{a≤x} μ(a)| ≪ x^(1−e).

In the forward direction every e strictly between 0 and d log(3/2)/(16 log 3 log 18) works. This upper endpoint is about 0.0079806 d. In particular statement 1 would exclude zeta zeros in Re s > 1−0.00798 d. Indeed by partial summation the Möbius Dirichlet series is holomorphic there, and its product with ζ equals 1 by continuation from Re s>1, away from the pole. This is a consequence, never an input.

## Extract a square near the lower corner

Fix a large integer X and freeze

    s = d log X / (8 log 3 log 18),    y = 4s log 3.

For every integer X≤n≤2X we have 0<y≤m/2, even as m changes. On the product arc |1−z|≤1/8 and the principal branch gives u^(−s)=3^(−s/2) z^(iy). Use the polynomial

    P(z) = 3^(−s/2) z^m Σ_{j=0}^m c_j (1−z)^j,
    c₀=1,    c_j/c_{j−1}=(m+j−1−iy)/j.

The infinite series inside is the binomial expansion of z^(−m+iy). With q=√5/2, each coefficient is bounded by q^j binom(m+j−1,j), since every real numerator part is at least m. This gives two bounds.

* P uses only powers m through 2m. Its coefficient absolute sum is at most Σ_{j≤m} (2q)^j binom(m+j−1,j) ≤ 2(8q)^m ≤ 2·9^m, by bounding the binomial by 4^m and summing geometrically.
* At j=m the term on the arc has magnitude at most (q/2)^m. Subsequent ratios are at most q/4. Therefore |P(z)−u^(−s)| ≤ 2(0.56)^m.

By statement 1 the weighted sum with K(u)u^(−s) has absolute value

    ≪ 9^m n^(2−d) + n²(0.56)^m.

The extra part of K contributes at most n²(3/2)^(−s). Removing it leaves the real square of Σ_{n<a≤√3 n} f(a)(n/a)^s. Both displayed errors are O(X²(3/2)^(−s)), since 9^m n^(−d) ≤ 9 exp(−d log X log 2/log 18) and −log(0.56)>log(3/2)/(8 log 3).

Extend the sum to infinity. For s≥2 its absolute tail is at most (√3)^(−s)(1+√3 n/(s−1)) by integral comparison. Hence uniformly across the block,

    T(n) = Σ_{a>n} f(a)(n/a)^s ≪ X^(1−b),
    b = d log(3/2)/(16 log 3 log 18).

## Recover every prefix

The frozen exponent makes the following identity exact:

    f(n+1) = ((n+1)/n)^s T(n) − T(n+1).

For X≤Y≤2X sum from X through Y−1. The result is T(X)−T(Y) plus Σ [((n+1)/n)^s−1] T(n). Each bracket is O(s/X) as s=O(log X). Thus the restricted sum on (X,Y] is O(X^(1−b) log X). Decompose a prefix into dyadic blocks, absorb the logarithm for any e<b and split off factors 1,2,3,6 with signs +,−,−,+ to obtain statement 2.

## Reverse direction and scope

In statement 2 take 0<e<1 by reducing it if necessary. The restricted prefix equals the sum of ordinary prefixes at x/(2^i 3^j) for i,j≥0 by convolution. Two geometric sums preserve the saving. In each row, split K into its constant pieces and use partial summation on the b phase, whose total variation is O(k) for k positive. Summing over a gives O((1+k)n^(2−e)). Choose d=e/2. The required band has k=O(log n), proving statement 1.

Each polynomial acts on the original ordered terms. The tail recurrence is a signed identity, with no matching or reuse of endpoint budgets. No principal window, RH or GRH is used. The argument does not infer statement 1 from W₀ alone. The crucial distinction is between bounding every rotated sum and controlling the particular signed combination needed for W₀. A direct estimate of that combination could avoid the stronger requirement.
