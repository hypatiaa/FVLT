# Four crossing rectangles with exact Möbius compensation

[Lean](CrossSquare.lean) · [Nucleus replay](CrossSquare.log) · [Reproduction](cross_check.py) · [Cases](cross.csv) · [Positive tests](OddJoint.md)

**Result.** Two arithmetic rectangles contribute a nonnegative square. Two others contribute its negative term by term. Their equal-cofactor slice is an endpoint-disjoint matching. This supplies actual cancellation on a specified subfamily. The remaining uniform estimate is open. No principal-window bound, RH or GRH is used.

## Scope and construction

Take integer n ≥ 6, H = floor(√3 n), Q the least power of two ≥ 4 exceeding H−n. For the construction require 8 dividing Q, automatic here. Let V contain the squarefree integers in (n,H] coprime to six. The early sum L counts each a < b in V with Q not dividing a+b once, with contribution

    2 μ(a) μ(b) (1 + [3n² < 2ab ≤ 4n²]).

For each odd residue r modulo eight let X be all squarefree x coprime to 6·5·7·13·17·19·23·97·127 with x ≡ r modulo eight and 81x ≤ n < 82x. For every ordered (x,y) in X × X use the following four unordered edges. The orientation a < b is fixed by their disjoint ranges.

| a | b | Factorizations of the multipliers | Contribution divided by 4μ(x)μ(y) |
|---|---|---|---:|
|85x|119y|5·17 and 7·17|+1|
|95x|133y|5·19 and 7·19|+1|
|97x|115y|97 and 5·23|−1|
|91x|127y|7·13 and 127|−1|

The first two rows use the common ratio 7/5 before cofactor scaling. I chose the other multipliers between the outer ranges to retain the full strip weight and reverse the arithmetic contribution. These factors modify completed Möbius readings. Rotation direction retains its meaning in the Helix instrument.

The eight ranges have strict order 85, 91, 95, 97, 115, 119, 127, 133, since each successive ratio exceeds 82/81. The band and strip tests follow from 85 > 82, 133² < 3·81² and

    3·82² < 2·85·119 ≤ 2·97·115 ≤ 2·91·127 ≤ 2·95·133 < 4·81².

The endpoint sums modulo eight are respectively 4r, 4r, 4r and 2r. None is zero. The cofactor restrictions preserve squarefreeness and membership. Multiplicativity gives the table without any assumption on the distribution of μ.

## What can be charged once

Fix one residue and put S = Σ_{x∈X} μ(x). The first two rectangles contribute 8S² and the last two contribute −8S². Each packet cancels even before taking the sum. In the preceding energy notation the first two rectangles satisfy M ≤ A, and on all four P = M = A. The same cancellation holds on any common subset of cofactor pairs by the pointwise identities.

* **Strict matching.** Take only y=x. Each x uses eight different sites. Multiplication by a fixed label is injective and the eight images are disjoint. The four residue classes do not share sites. There are 4Σ #X disjoint edges. These can be set aside without any further matching credit from those sites.
* **Algebraic sum.** The full rectangles contain 4Σ (#X)² distinct edges. An endpoint recurs for different partners. Only the diagonal slice above is claimed as a matching here. The larger sum gives no extra endpoint allowance. The complement still includes every unselected edge, even one touching an already used endpoint.

For n = 900, x = 11 gives (935,1309), (1045,1463), (1067,1265), (1001,1397). The sum is +4 +4 −4 −4 = 0. This leaves L = 4 unchanged. At 10,000 this particular set is empty. At 2,000,000 there are 2,636 selected edges out of 99,026,416,514 early edges, including 204 strict matching edges. The two squares summed over the classes contribute +568 and −568.

There are asymptotically linearly many cofactors even in each residue, with a small constant. To see this fix a compatible progression avoiding all forbidden primes by CRT. In an interval of length Y = n/(81·82) and fixed progression modulus d there are Y/d + O(1) candidates. Removing multiples of other prime squares costs at most (Y/d) Σ_{k≥5} k⁻² + O(√n). The series is at most 1/4. Hence the algebraic family has quadratic size, while the matching has linear size. This says nothing about exhausting the complement.

## Why independent conditions are a real hurdle

The [GLn aggregate comparison](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/IndependentConditions.lean#L134) requires inequivalent orbit labels. The [Bézout argument](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/Bezout.lean#L16) uses separated supports and a rank estimate. Here is a test of one possible finite analogue, without invoking those results.

For x < y in X, swapping the cofactors in either original row preserves the product. Changing the scale 17 to 19 preserves the ratio. The resulting four edges form a rectangle in product and ratio coordinates. Every additive label f(product)+g(ratio) has zero alternating difference there. For each x < y the relation has separate edge support, so these are independent relations on the columns. A multiplicative interaction of two labels that distinguish the two products and two ratios detects this difference. This obstructs just the separate additive encoding. The relation alone gives no physical cancellation since these four arithmetic weights have equal sign.

## Independent frequency route, with two corrections

Product thresholds suggest a Mellin transform. The relevant factor is a complex square. A magnitude square would instead compare a ratio. Also the reflection exclusion is essential, since two odd integers can sum to a multiple of Q. A finite version avoids improper inversion and endpoint conventions.

Use N = 4n and t(a) = floor(n log(a/n)). Define u = floor(n log(3/2)), v = floor(n log 2). On indices 0 ≤ j < N use f(j) = 1 + [u < j ≤ v]. Put

    c(k) = (1/N) Σ_j f(j) exp(−2π i k j/N)
    Z(k) = Σ_{a∈V} μ(a) exp(2π i k t(a)/N)
    F = Σ_k c(k) Z(k)².

The finite geometric sum gives F = Σ_{a,b∈V} μ(a)μ(b) f(t(a)+t(b)). Since H < 2n the addresses add without wrap. Keep the zero frequency. Let W be the full ordered sharp sum, including diagonal and late pairs. At either upper threshold T = 3/2 or 2, every true ab ≤ Tn² passes the rounded comparison. A false inclusion has 0 < n log(ab/(Tn²)) < 2. For fixed a this means b lies less than four sites above Tn²/a, by log z ≤ z−1 applied to Tn²/(ab) and b ≤ 2n. Thus |F−W| ≤ 8D where D = #V. Diagonal and late costs are each at most 2D, the latter by [reflection uniqueness](ConductorFold.md). Therefore

    |F−L| ≤ 12D ≤ 12n.

This gives a uniform transfer in both directions. The missing estimate is the signed frequency bound |Σ c(k)Z(k)²| ≤ Cn. No absolute bound on individual modes is inferred.

Run python -B cross_check.py beside grid_check.py. The eight rows check the rectangles and count early edges. Frequency columns are filled through 200,000 using enclosed decimal logs and exact integer prefix sums. At 900 the direct floating-point Fourier synthesis also agrees to within 10⁻⁶ with F = 234, while W = 254 and L = 4.

Lean checks the separate interval, congruence, Möbius, block, cancellation and label identities plus finite synthesis, rounding, logarithmic width and the conditional error combination. The population assembly, asymptotic count, Fourier inversion and aggregate counting arguments are written derivations. Numerical checks are separate. The external source comparison is not a verification of that project.
