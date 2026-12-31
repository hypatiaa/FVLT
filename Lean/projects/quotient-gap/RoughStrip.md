# A centered product sum with the large collisions removed

[Lean](RoughStrip.lean) · [Nucleus replay](RoughStrip.log) · [Exact test](rough180.py) · [Type II source](TypeTwo.md) · [Signed reconstruction](SignedArc.md)

**Reduction for review.** Put U=floor(n^(1/3)), L=1+log(2n). The actual signed reconstruction S at the constant-error depth of SignedArc satisfies

    S = R + O(n^(5/3) L^13).

Here R is one signed sum over a restricted set of product pairs. A fixed power saving on R would give a fixed saving for S and W₀, and conversely, with the transferred exponent saving reduced to any positive value below both the input saving and 1/3. The estimate on R is open. The error is too large for a linear transfer.

## Keep the constant term

Use all integers n<x≤√3 n. Let z(x)=1 if x is coprime to six and 0 otherwise, f=μz pointwise, u=f restricted to [1,U], v=f−u. Let * mean Dirichlet convolution, δ its identity. Define

    b=δ−u*z,    A=v*b,    c=(Σ_{d≤U} u(d)/d)² / 3,    g(x)=A(x)−c.
    K(x,y)=1+1{3n²<2xy≤4n²}.

A pair is retained when gcd(x,y)≤U and neither coordinate is divisible by any t² with t>U. Define R by summing

    K(x,y)[A(x)A(y)−c(A(x)+A(y))+c²]

over retained ordered pairs. The expression includes c even at integers divisible by 2 or 3. The signed rotations have already been recombined, with |S−W₀|≤2. Do not apply an absolute bound to the three displayed pieces separately.

## Arithmetic transfer

Because f*z=δ, b=v*z vanishes through U. Expanding as in TypeTwo gives f=2u+A−u*u*z. On the band u=0. On any interval (l,h] inside the band the sum of u*u*z equals

    Σ_{i,j≤U} u(i)u(j) [(h−l)/(3ij)+O(1)] = c(h−l)+O(U²).

Indeed each complete period of six has two admissible integers, and the two ends cost a constant, including after rescaling by ij. Replacing length by integer count costs O(c), with c≤L². Thus every K-row applied to f−g costs O(U²), since it is the whole interval plus one subinterval. By symmetry replace one coordinate at a time. The error is O(U²) times the combined absolute mass of f and g.

Write τ_j(x) for the number of ordered factorizations into j positive integers. Since |b(e)|≤τ₂(e) above U and b vanishes below or at U, |A(x)|≤τ₃(x). Summing τ₃ through X gives at most X(1+log X)² by counting the first two factors with harmonic weights. Consequently the replacement costs O(n U² L²).

## Large collisions

For d≤2n let G(d) be the sum of |g| on band multiples of d. Submultiplicativity gives

    G(d) ≪ (n/d) L² τ₃(d).

For clarity, a triple factorization of dm can be split deterministically into triples for d and m by allocating the prime powers of d greedily across its three cells. Multiplication reconstructs the original triple. Similarly τ₃(t²)≤τ₃(t)²≤τ₉(t). For the last inequality encode two triple factorizations of t by a 3 by 3 table for each prime, whose row and column sums are the two exponent triples. A greedy nonnegative integer filling exists since the margins have equal totals, and the margins are recovered from the table. Finally Σ_{t≤2n} τ₉(t)/t ≤ L⁹ by nine harmonic sums.

Counting a discarded pair more than once only enlarges this absolute upper bound. Its total cost is at most

    2 Σ_{U<d≤2n} G(d)² + 4 G(1) Σ_{U<t≤√(2n)} G(t²)
      ≪ n² L⁴ Σ_{U<d≤2n} τ₉(d)/d²
      ≤ O(n² L^13/U).

Together with the row replacement and SignedArc this gives the claimed error. Every nonzero A(x)A(y) summand has x=ab, y=de with a,b,d,e>U. The two square exclusions and gcd test make these four factors pairwise distinct. This is local to the tuple. Products are grouped before the estimate, and no matching credit is inferred for occurrences of an endpoint in multiple tuples. No principal window, original bound, RH or GRH is used.

## Exact finite checks

The script verifies f=A−u*u*z on every band site and computes rational corrections before display rounding. The first three contributions are on the full band before exclusion. Removed is their signed contribution on excluded pairs.

| n | U | W₀ | AA | cross | constant | removed | R |
|---:|---:|---:|---:|---:|---:|---:|---:|
|40|3|39|38|−140|135.22|20.56|12.67|
|900|9|254|10290|−23054.90|12969.89|809.33|−604.34|
|2000|12|252|31525|−66863.30|35380.62|2507.23|−2464.91|
|5000|17|−488|77275|−151655.47|73878.44|2468.13|−2970.16|

At n=900 the sign changes. This is an asymptotic error comparison, not relative accuracy.

**Formal scope.** Lean checks the finite symmetric replacement, an exclusion bound via the count and a common magnitude bound, their combination, and the four-factor distinction. The sharper weighted divisor estimate above, the arithmetic specialization and the asymptotic transfer are hand deductions. No bound for R is claimed.
