# A negative direction survives every nonnegative scale average

[Finite Lean algebra](PrimeTrace.lean) · [Nucleus replay](PrimeTrace.log) · [Integer experiment](prime183.py) · [Prime controls](PrimeCube.md) · [Signed reconstruction](SignedArc.md)

**Hand theorem.** For each sufficiently large N there are two real vectors X,Y on the squarefree sites coprime to six in (N,2√3 N]. Each is a half-difference of two coprime-multiplicative sign controls, supported as a difference only on primes. For every integer N≤n≤2N simultaneously,

    W_n(X) + W_n(Y) ≤ −c N²/log² N

with an absolute c>0. Here W_n(h) sums K_n(a,b)h(a)h(b) over ordered pairs n<a,b≤√3 n, with K_n = 1 + indicator(3n²<2ab≤4n²). The constant and strip stay together.

Consequently any nonnegative weights on those n totaling one give a weighted value at most −c N²/(2 log² N) for at least one of the two vectors. Even adding an error uniformly O(N^(2−δ)) on these two vectors for fixed δ>0 cannot restore positivity on the span. This includes linear-size diagonal allowances. The result also applies to averages of W_n/n² by reweighting, with obstruction of order 1/log² N. This rules out a direct positive quadratic form on that space. It says nothing against positivity restricted by stronger arithmetic hypotheses or involving additional main terms of sufficient size.

## The sign calculation

Set L=log(3)/2, a=log(3/2), b=log 2=2L−a, t=4π/L. On [1,√3]² integrate (1+indicator(3/2<xy≤2)) cos(t log(x/y)) against dx dy. Call the result J.

The constant gives |(exp((1+it)L)−1)/(1+it)|² = (4−2√3)/(1+t²). In log coordinates u=log x,v=log y put r=u+v. Integrating the difference u−v, including its Jacobian 1/2, gives the strip integral

    ∫[a,L] (exp(r) + 3 exp(−r)) sin(tr)/t dr.

Here the reflected second half uses 2L−r as the width. Integrating the two exponentials gives

    (1+t²) J = 4 − 4√3 + (7/2) cos(ta) + sin(ta)/(2t).

Since (3/2)^3>3 and (3/2)^8<27, we have 2/3<a/L<3/4. Thus 8π/3<ta<3π and cos(ta)≤−1/2. With t>1 and √3>3/2 the numerator is at most −3. This tests opposite frequencies, distinct from the same-frequency diagonal in [SignedPair182](SignedPair182.md).

## One pair of witnesses across all scales

Start on primes N<p≤2√3 N with the two coordinates cos(t log(p/N)), sin(t log(p/N)). Round each sequence separately in increasing prime order. Maintain the sum of target minus assigned value. Add the next target and assign +1 if that interim sum is nonnegative, −1 otherwise, then subtract the assigned value. The discrepancy stays in [−1,1], so each interval costs at most 2. Extend both vectors by zero on composites.

Each row is the sum of two interval indicators. Replacing both coordinates successively in each quadratic form costs O(N) overall. Before rounding the sum of the two forms uses cos(t log(p/q)) by the cosine difference identity. By the ordinary prime number theorem,

    (log N/n)² (W_n(X)+W_n(Y)) = J + o(1)

uniformly in n. Indeed the measure giving mass log N/n at each p/n in (1,√3] converges to length on any fixed subinterval uniformly over N≤n≤2N, by the endpoint asymptotics and log n/log N → 1. Product rectangles follow by multiplication. A fixed fine mesh sandwiches the bounded integrand by step functions with arbitrarily small integral gap since the two hyperbolas have area zero. Let N grow first. Rounding costs O(log² N/N) in this normalization. This proves the claim with c=−J/2 for large N.

To realize X, use the [PrimeFold](PrimeFold.md) idea. Flip μ on multiples of primes marked +1 to obtain one global function, and use the complementary primes in the same range for the other. Each is μ times the product of −1 over its selected prime divisors. On the allowed sites a composite containing such a prime exceeds 5N, outside the union. Hence both agree with μ on every allowed composite, and half their difference is exactly X. Repeat for Y. Each control preserves fresh prime flips at all primes ≤N and multiplicativity on coprime inputs. **The differences themselves need not be multiplicative.** This argument tests the span, not the four individual values. No matching capacity is assigned to any endpoint. The two vectors test one matrix and the scale weights are normalized.

The pointwise polynomial error in SignedArc applies also to these bounded vectors. Recombining rotations first costs ≤2 per vector at constant-error depth, so the negative direction persists for the real part of that reconstruction. For individual normalized forms the error is ≤2/n². The signed reconstruction cannot repair this positivity test by itself.

## Limits and replay

Nucleus Lean and leanchecker verified the scalar numerator bound under supplied inequalities, finite trace addition, the averaging implication and polarization. Integration, prime asymptotics, rounding transfer and the control construction above are hand arguments. The script uses floating-point trigonometry to choose signs, then integer sums for the two forms. For 33 evenly spaced samples using floor at each scale, the maximum combined reading was −11918 at N=10000, −864272 at N=100000 and −62120926 at N=1000000. These checks do not establish uniformity.

The true initial values μ(p)=−1 exclude the chosen prime orientations. A remaining test is a positivity inequality restricted to the actual prime vector with its composite cross term fixed by the multiplication law. This argument supplies no fixed power saving for W₀, uses no principal-window estimate, RH, GRH or original bound, and does not change the exponent for the full sum.
