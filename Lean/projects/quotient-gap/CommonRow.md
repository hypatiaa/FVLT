# The common row and a four-step contraction

[Finite Lean lemmas](CommonRow.lean) · [Nucleus replay](CommonRow.log) · [Rational certificate and exact checks](row184.py) · [OneProduct](OneProduct.md) · [Signed cutoff tests](SignedPair182.md)

**Hand theorem with a rational computation.** A uniform fixed power saving on the single unweighted common row P defined below is equivalent, at the level of existence of a saving, to ordinary Möbius prefix power cancellation. This is a test of a proposed proof strategy. The theorem does not assume or establish either saving and does not prove this converse for W₀.

## Keep the mixed terms

Write r=√3, f(j)=μ(j)1{(j,6)=1}, I=(n,rn] on integers. B is the ordered bilinear form on I with kernel 1+1{3n²<2xy≤4n²}. The vector 1 includes every integer in I. Define

    A=B(1,1) ≍ n²,    P=B(f,1),    W₀=B(f,f).

For the actual OneProduct cutoffs M=ceil(2√n), U=floor(n^(1/4)), set C=u_M*u_U*z, c=s_M s_U/3, T=f+C and G=f+E as there. Here z indicates coprimality with six and * is Dirichlet convolution. The interval discrepancy of C−c is O(MU) by counting z separately for each divisor pair. The ramp cancels the length term of C, leaving E with interval discrepancy O(MU L₀), L₀=1+log(2n). Indeed each of its M rows has error O(U) times a weight O(L₀), with length term summing to −c times length. Replacing real lengths by integer counts costs O(L₀²) at most.

Each kernel row uses two intervals. Thus |B(f,E)| ≪ n MU L₀ and |B(E,E)| ≪ n MU L₀⁴ since the absolute mass of G is O(n L₀³) by |G| ≪ L₀ τ₃. The gcd>U deletion on G costs O(n² L₀^15/U) from the sum over d>U through 2n of twice the squared multiple bounds O((n/d)L₀³ τ₃(d))², using τ₃²≤τ₉ and nine harmonic sums. Consequently the corrected mixed term and the correction square are already power-small. They cannot offset an obstruction larger than their combined size. No cancellation assumption enters. [SignedArc](SignedArc.md) adds at most 2 in unnormalized units.

Before the ramp, the larger correction gives

    B(f,C)=cP+O(n MU),    B(C,C)=c²A+O(n MU L₀²).

This follows by two row replacements, as both C and c have absolute mass O(n L₀²). In B(T,T)−2B(T,C)+B(C,C), the terms involving cP and c²A cancel algebraically. Their cancellation does not bound W₀. No division by c is justified.

## What the weighted row knows

Suppose |P(n)| ≪ n^(2−δ) for all large integers n and some δ>0. Then for every 0<η≤min(δ,1/256) the ordinary Möbius prefix through X is O(X^(1−η)). Conversely any ordinary prefix power saving with exponent in (0,1) gives the same exponent saving for P.

To prove the first direction, counting the second coordinate gives

    P(n) = n ∑_{n<j≤rn} f(j) h(j/n) + O(n),
    h(u) = r−1 + min(r,2/u) − max(1,3/(2u)),   1≤u≤r.

The extra interval is nonempty throughout. The sum without the outer n changes by O(1) on passing to any real x in [n,n+1], by boundedness and Lipschitz continuity of h and O(1) boundary sites. Write F(x)=x⁻¹∑_{j≤x} f(j), zero for x<1. Partial summation, dividing the sum by x and putting X=rx, gives

    D F(X) = H F(X/r) + ∫₁ʳ u h′(u) F(Xu/r) du + O(X^(−η)),
    D = r h(r)=5−2r,    H=h(1)=2r−5/2.

For all X>0 the error bound holds on enlarging the constant. Put L=log r and v=log(r/u)/L. The integral is a delay operator evaluating F(X r^(−v)). Its measure has density L times −2, −1/2, 3/2 on successive intervals cut at α=log(2)/L−1 and 1−α within [0,1]. Denote this signed measure plus H times the unit atom at 1 by Q. Its total variation divided by D is about 1.04, so the one-step absolute estimate fails.

The certificate below proves ‖Q*Q*Q*Q‖TV < 0.99 D⁴, now using additive convolution of delays. Four substitutions before taking absolute values cost O(X^(−η)) in errors since each delay is bounded. For any finite Y the supremum of X^η |F(X)| over 0<X≤Y is finite and is at most a fixed constant plus 0.99 r^(4η) times itself. This coefficient is below one because 0.99^256 · 9 < 1. Absorb uniformly in Y. The original μ prefix follows using μ=f*(δ₁−δ₂−δ₃+δ₆), now with Dirichlet convolution. Conversely f is μ convolved with the indicator of products of powers of 2 and 3. The two geometric series converge for prefix exponent 1−η>0. Partial summation against h and the row count give the converse.

## Rational certificate for the delay measure

Work in v coordinates so that the atom never shifts under approximation. Replace H,L,α by 0.9641, 0.5493, 268/1024 to obtain Q₀. Total variation error is at most

    |ΔH| + 2|ΔL| + 0.5493 · (7/2)|Δα| < 1/3000.

Both norms are below 1.61. The log bounds in the script sum the first 24 terms of twice the atanh series for (x−1)/(x+1) and bound the remainder geometrically. Telescoping fourth powers costs ≤4·1.61³/3000. Use D>1.5358.

Let N=1024, ρ the density part of Q₀, m=‖ρ‖₁. Deposit each cell mass at its left endpoint, keeping the atom at 1, and call the lattice measure V. The integer convolution script squares the mass vector twice with common denominator 20000N per factor. The resulting norm is

    ‖V^(*4)‖TV = 955792961526892132115646367744 / 175921860444160000000000000000.

A lattice histogram alone would miss an error. In each term with k≥1 density factors, retain one exact density, moving only the other k−1 factors to left endpoints. Translation by d changes that density in L¹ by at most 7·0.5493 |d| from its jumps including both ends. The total error is bounded by

    ∑_{k=1}^4 binom(4,k) 0.9641^(4−k) m^(k−1) (k−1) 7·0.5493/N.

Every term so approximated is the corresponding lattice convolution spread uniformly over one cell to the right, because ρ is constant on each cell. The pure atom stays at 4 where no other lattice term has mass. Therefore the combined approximate norm equals the displayed lattice norm, retaining cancellations across different k. Dividing by 1.5358⁴, the lattice, translation and perturbation bounds are below 0.977, 0.005 and 0.0011 respectively. Their direct rational sum is below 0.98258.

## The alternative left open

Set v=f−(P/A)1, so B(v,1)=0. The exact decomposition is

    W₀ = P²/A + B(v,v).

A separate fixed saving on the first term would already require the prefix breakthrough above. If a fixed saving |W₀|≤E holds and P²/A≥2E, then B(v,v)≤−P²/(2A) and its difference from −P²/A has size at most E. This identifies the sign and magnitude required in the large-row regime. It does not prove such compensation. In particular the hand theorem imposes no necessity of prefix cancellation from W₀ alone. A possible next test is to derive the negative centered contribution from actual prime and composite correlations in this regime, rather than upper-bound the two pieces separately.

All identities use ordered sums, no matching or additional endpoint allocation. No principal window estimate, RH or GRH enters. The script checks the split by integer arithmetic at n=900, 2000, 65536, 262144, 1048576. At the last scale the row square is about 12.71 while W₀=−26190. Nucleus Lean and leanchecker cover seven finite algebra and margin lemmas. The convolution numerator is computed externally in Python. The analytic argument, counting estimates and application to arithmetic remain hand proofs.
