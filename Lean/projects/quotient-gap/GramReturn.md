# What the global determinant would prove

[Original GeoGebra construction](OraclePath.md) · [Ten finite lemmas](GramReturn.lean) · [Nucleus replay](GramReturn.log) · [Rational grid certificate](grid197.py) · [Global Gram test](WeilGram.md) · [Product triangle](EdgeShift.md)

**Hand theorem for review.** A fixed power saving for the full Gram test is equivalent, with changes of exponent, to a fixed power saving for the restricted Möbius prefix. This would imply a fixed zero-free strip for ζ. This result does not assert such a strip. The key extra input in the converse is control of two independently moving scales. The original diagonal W₀ alone does not supply that input in this proof.

## Quantifiers

Write r=√3, f(m)=μ(m)1{gcd(m,6)=1}, F(X)=sum over positive m≤X of f(m). Define

    K(u,v) = 1{1<u,v≤r} (1+1{3/2<uv≤2}),
    S(X,Y) = sum over m,k of f(m)f(k) K(m/X,k/Y).

Thus W₀(n)=S(n,n) with no normalization. Use the matrices of WeilGram, so H(a,b)=S(n/a,n/b) on indices a,b≤rn coprime to six, including nonsquarefree indices. Write T(n)=sum H(a,b)². The following existential assertions are equivalent.

1. Some d>0 gives T(n) ≪ n^(4−2d) for all positive integers n.
2. Some d>0 gives |H(a,b)| ≪ n^(2−d) simultaneously for all such a,b≤√n and all n.
3. Some η>0 gives |F(X)| ≪ X^(1−η) for all real X≥1.

By WeilGram, (1) is equivalent to bounded |det(G+i K_n/n^(2−d))| for some d>0, where K_n has entries K(x/n,y/n). The global two-sided semidefinite test there also implies (2), by bounding every entry by the operator norm. Conversely (1) bounds that norm. No endpoint matching occurs. The proof neither claims nor uses independent matching capacity across different dilations.

Clearly (1) implies (2). For (3) implies (1), shrink η below 1/2. Each row selects two intervals counting the base and bonus. Sum in the first variable to get |H(a,b)| ≪ (n/a)^(1−η) n/b, valid even for scales between 1/r and 1. Square, then sum both convergent reciprocal-power series.

## Moving the scales independently

Assume (2), reduce d to at most 1/4 and put h=d/16. For large real N and any X,Y in [N^(1−h),N^(1+h)], choose n=floor(N^(1+4h)). Round n/X,n/Y to integers a,b coprime to six within distance two. They are of size between constant multiples of N^(3h) and N^(5h), so are ≤√n. Both relative errors are O(N^(−3h)). Moving the band changes O(X N^(−3h)+1) first-coordinate rows, with the analogous cost in the other coordinate. Each retained row moves each reciprocal endpoint by O(Y N^(−3h)+1). Since |f|≤1, this proves

    |S(X,Y)|/(XY) ≪ N^(−3h) + N^((2−d)(1+4h)−2+2h) ≪ N^(−3h).

In particular the left side is O(exp(−3L)) for L=h log N. Only one common n is needed for this entire box.

## A nonvanishing diagonal multiplier

Let l=log r and k(u,v)=exp(u+v) K(exp u,exp v). Use Fourier convention exp(−iξu) and let m(ξ,ζ) be the Fourier transform of k. For s=1−iτ, A=log(3/2), R=r^s and Q=(2/r)^s the triangle integration of EdgeShift gives

    s² m(τ,τ) = 2(R−1)²−(R−Q)²+(Q²−1)[(As−1)exp(As)+1]
               = 3^s−4r^s+1+2^s+(3/2)^s+As(2^s−(3/2)^s).

For |τ|≥160 the last term has modulus ≥|s|/5 and the others together at most 15. Thus |m|≥1/(10|s|). On [0,160] the linked Python certificate gives a grid minimum lower bound of 0.001276 before arithmetic allowances, step 0.001. Negative τ follow by conjugation. Along the diagonal the derivative has modulus ≤2l·2(r−1)²<1.21, directly from the integral. The nearest grid point therefore costs ≤0.000605. With the allowances below, |m|≥0.0003 on the compact interval.

Certificate details. The integer unit is 10^(−30). The rational atanh series bounds each log error by two units including flooring. Halving log 3 with flooring costs at most two units total. The 16-term Taylor step for each unit phasor has remainder below one unit by the script's geometric test. Allowing log errors and two component floors gives step error below five units in complex modulus. The exact evolving powers have modulus ≤3, starting errors ≤1 unit. With the approximate power bounded by 4, one recurrence increases error by at most 4·5+2 units (exact turn of modulus one and one complex floor). Induction gives less than four million units throughout, validating 4. The factor As is below 66 in modulus with error below 400 units. The triangle inequality gives less than 10^10 units error in the numerator and hence below 10^(−10) after division by |s|²≥1. The integer square root and final division round down. Run without Python optimization.

There are fixed c>0 and 0<ρ<1/4 such that

    |m(τ+u,τ+v)| ≥ c/(1+|τ|) for complex |u|,|v|≤2ρ.

Indeed both first partial derivatives are O(1/(1+|τ|)) on the unit polydisk about (τ,τ). Integrate first in the first spatial coordinate on each of the two intervals for fixed second coordinate. The amplitudes after removing exp(−iτu) in that coordinate and their first derivatives are uniformly bounded on the compact support, even with the coordinate factor from differentiation. One integration by parts suffices for large |τ|. Integrate over the bounded second interval and use the diagonal lower bound with a small fixed radius.

## Local inversion with exponentially small leakage

Use the signed measure ν with atoms f(j)/j at x=log(j/N), restricted to |x|≤2L. Its total variation is O(L) for L≥1 and O(1) per unit interval. For |t|,|u|≤L,

    B(t,u) = integral k(x−t,y−u) dν(x)dν(y)
           = S(N exp t,N exp u)/(N² exp(t+u)).

The restriction loses nothing since l<L. Thus B is O(exp(−3L)) there, O(1) everywhere and supported in [−3L,3L]².

Fix real τ. Set p(x)=exp(iτx−x²/(2L)). Construct the test

    g(t,u) = L/(2π) integral over [−ρ,ρ]²
      exp(−L(v²+w²)/2) exp(i(τ+v)t+i(τ+w)u) / m(τ+v,τ+w) dv dw.

Convolving k with g cancels the multiplier exactly on this frequency square. Gaussian inversion and the omitted Gaussian tails give k*g(x,y)=p(x)p(y)+O(exp(−c₁L)) uniformly, for an absolute c₁>0. All exchanges use finite measures and bounded frequency ranges. The test is O(1+|τ|) everywhere. When |t|≥L, shift the v segment by i sign(t)ρ/2. On the translated segment the exponential costs at most exp(Lρ²/8−Lρ/2). Both vertical sides cost at most exp(−3Lρ²/8). The reciprocal is analytic and O(1+|τ|) throughout by the polydisk estimate. The same argument applies to w if |u|≥L. Hence outside the central box g is O((1+|τ|) exp(−c₂L)), absorbing polynomial factors by reducing c₂.

Integrating B g over its support therefore yields, for some b>0 independent of τ,N,

    |integral p(x) dν(x)|² ≪ (1+|τ|) exp(−bL).

Here the unconjugated square arises first, and its modulus is the squared modulus. This is why the same-direction multiplier matters. The proof never divides by a multiplier far from the frequency diagonal.
## From local packets to the sharp prefix

Take 0<b<1 by reducing the preceding exponent. Put ε=exp(−bL/10). Smooth the indicator of (−log 2,0] by convolution with a fixed smooth unit-mass nonnegative mollifier supported in [−ε,ε] after rescaling. Multiply this cutoff by exp(x+x²/(2L)) to obtain w. It has bounded support and L¹ norm, and its second derivative has L¹ norm O(ε^(−2)) by the product rule. Hence its Fourier transform is bounded by C ε^(−2)/(1+τ²). By Fourier inversion and the packet bound,

    |integral w(x) exp(−x²/(2L)) dν(x)|
       ≪ ε^(−2) exp(−bL/2) integral (1+|τ|)^(1/2)/(1+τ²) dτ.

Removing the smoothing costs O(ε+1/N) by counting the two endpoint intervals. The sharp expression equals (F(N)−F(N/2))/N exactly. This proves (3) by dyadic summation, for example with η=bh/10. No logarithmic-width or normalization loss is omitted.

For Re s>1 the Dirichlet series equals 1/[ζ(s)(1−2^(−s))(1−3^(−s))] by the full inverse. By partial summation (3) continues the series holomorphically to Re s>1−η. Uniqueness of continuation excludes zeros of ζ there. No assertion of RH follows from a small unspecified η.

## Scope

The analytic argument above is a hand proof for review. The grid is a separate integer computation. Lean checks the diagonal algebra, mesh and large-frequency inequalities, rounding recurrence, entry bound, exponent comparison and square extraction, plus three original-pen lemmas in the linked construction. It does not verify the analytic inversion, the grid execution, or a power saving. The existing unconditional pointwise estimate remains the [ScaleTone hand bound](ScaleTone.md). For the original sum, the decisive distinction is that S(n,n) supplies one moving scale, while the trace proof used two. A future positivity argument should keep the single signed direction unless it also supplies the stronger prefix estimate.
