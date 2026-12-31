# What exact factor balance leaves in the moving strip

For the actual OneProduct data write z for the indicator of coprimality with six, f = μz, u_J for its restriction through J and * for Dirichlet convolution. Take U = floor(n^(1/4)), A = floor(n^(5/8)), b = δ − u_U*z, T = (f−u_A)*b and C = u_A*u_U*z. Since f*z = δ, expansion gives T = f−u_A−u_U+C. On n < x ≤ √3 n this gives f = T−C exactly. This re-expands the original target before the gcd cutoff. It does not identify T with the full corrected OneProduct convolution.

Write B for the ordered bilinear sum with K = 1 + indicator(3n² < 2xy ≤ 4n²). Then W₀ = B(T,T) − 2B(T,C) + B(C,C). SignedPair182.lean verifies this finite algebra for symmetric integer kernels given the pointwise difference. Nucleus Lean and leanchecker passed. Everything below is a hand argument or finite calculation.

| n | B(T,T) | −2B(T,C) | B(C,C) | W₀ |
|---:|---:|---:|---:|---:|
|65536|25156|−58210|31007|−2047|
|262144|14885|−62848|51314|3351|
|1048576|171461|−341048|143397|−26190|

For any subinterval of length H, counting z gives sum C = H s_A s_U/3 + O(AU), where s_J = sum of f(d)/d through J. Applying this twice to the two intervals in each row replaces C by its constant density with O(n^(15/8) log²(2n)) total error since the absolute masses of C and T are O(n log²(2n)). The remaining signed combination still needs a saving. Smallness of the separate terms is not inferred.

## A control that survives the gcd cut

Let t tend to infinity through multiples of 6000 and n=t^5. Replace the two factors by signed indicators on integers coprime to six. For the large factor use intervals starting at 1.02 t³ and 1.275 t³, each of length t³/1000. For the small factor start at t² and 1.25 t², each of length t²/1000. Use left-closed right-open intervals with signs + then −. Both factors sum to zero exactly. They lie in the separated ranges for large t. All products lie in the band. The convolution has masses P, −2P, P on three disjoint product ranges, P = n/9000000.

In an ordered pair of products let k count upper choices among the four factors. Then xy/n² lies between 1.02²(5/4)^k and that number times 1.001^4. Only k=2 enters the extra strip. All six such choices have positive sign. The constant contribution vanishes and the strip contributes exactly 6P².

The convolution is bounded by the divisor count τ. The absolute loss for gcd > U is at most a constant times n² log²(2n) times the sum of τ(d)²/d² for d>U through 2n, by τ(dj) ≤ τ(d)τ(j). This is O(n² log⁶(2n)/U) using τ² ≤ τ₄ and four harmonic sums. Thus the retained sum is still quadratic. No matching credit is taken and no disjointness across tuples is claimed.

This control rules out a general power saving from separated supports, exact factor balance and the gcd gate alone. It changes both arithmetic factors. It does not exclude a gain from their common Möbius origin. A next test is to retain the true b and estimate its signed sums across the three multiplicative ranges before combining with w.

## Stronger test retaining the actual short factor

**Hand implication.** A fixed saving for the retained sum uniformly over bounded, exactly balanced long factors, even supported on integers coprime to six, would already give a fixed power saving for ordinary Möbius prefixes. This uses the actual b. It does not apply a uniform assumption to the requested specific w.

Set n=q^4 for each sufficiently large integer q, so U=q and M=2q². Take D=6 ceil(q²/6). On a in (3q²,4q²] coprime to six set h(a)=1 and h(a+D)=−1, and put h=0 elsewhere. Then sum h=0, while

    Hq = sum h(a)/a = sum D/[a(a+D)] ≫ 1

where the right sum runs over the positive block. There are q²/3+O(1) terms, each at least 1/(24q²) for large q. All used a are above M, all associated e=x/a on the band are between U and √n. Put G=h*b. For every real subinterval I of the band the exact short-factor divisor count gives

    sum_{x in I} G(x) = c |I| + O(q³),     c = −s_q Hq/3.

Indeed each a incurs O(q) error and the block has O(q²) entries. Replacing real length by integer count changes this by O(log q). Every row of K is a sum of two intervals. Since sum |G| ≪ n log²(2n) by the divisor bound and |c| ≪ log q, replacing both coordinates successively yields

    B(G,G) = c² B(1,1) + O(n^(7/4) log²(2n)).

Here |G| ≤ τ₃. The gcd > q deletion costs O(n² log^13(2n)/q) by the same multiple count as OneProduct, using τ₃² ≤ τ₉. Hence B(1,1) ≫ n² forces, from a hypothetical O(n^(2−δ)) gated estimate for these h alone,

    |s_q| ≪ q^(−2δ) + q^(−1/2) log^7(2q).

For any 0<η<min(2δ,1/2), summation by parts gives sum_{d≤X} f(d) = O(X^(1−η)). Restore the factors 2 and 3 by multiplying f in Dirichlet convolution by the finite sequence with entries 1,−1,−1,1 at 1,2,3,6 respectively. The same bound follows for ordinary μ. No RH or cancellation premise enters the implication other than the explicit hypothetical estimate being tested.

This pinpoints the price of dropping the true long-factor law. It is a conditional implication, not a counterexample for the actual pair. The actual long factor restores s_Y in reciprocal sums, so the unresolved question is quantitative compensation between that prefix and the moving short-factor discrepancy. No endpoint pairing is used.

## Carbon diagonal test checked by direct integration

Put L=log(3)/2, a=log(3/2), b=log 2. Integrating exp(s(u+v)) on [0,L]² against the kernel gives the full square plus the integrals of r exp(sr) on [a,L] and (2L−r) exp(sr) on [L,b]. Thus for the diagonal transform Φ,

    s² Φ(s,s) = sa(2^s−1.5^s) + 3^s + 2^s + 1.5^s − 4·3^(s/2) + 1.

For real part between 1/2 and 1 the first magnitude is at least |s| a(√2−√1.5) > 0.076 |s|. The remaining magnitude is below 14.43. Consequently the diagonal response is nonzero for |s|≥200. This rules out automatic annihilation of a single such mode. It gives no isolation of a pole in the complete transform and excludes no cancellation among distinct mode pairs.

## Adjacent blocks with both factors arithmetic

[Checked finite algebra](SignedPair182.lean) · [Nucleus replay](SignedPair182.log) · [Exact checks](signedpair182.py) · [OneProduct](OneProduct.md)

**Hand result.** The following stronger, blockwise strategy would require ordinary Möbius power cancellation. It does not show that W₀ itself requires that estimate.

Let n=q⁴, q large integral. Vary both cutoffs A,U independently in [q,2q], defining T(A,U)=(f−u_A)*(δ−u_U*z). This is a diagnostic family, unlike the separated A=M and U of OneProduct. For q≤r≤s≤2q take the mixed difference

    D = T(r,s) − T(q,s) − T(r,r) + T(q,r)
      = (u_r−u_q)*(u_s−u_r)*z.

The two increment supports are disjoint. Set x=s_r−s_q and y=s_s−s_r. On every subinterval of the physical band the sum of D is xy/3 times the length plus O(q²), by counting z for each divisor pair. Thus, with B_q restricting the ordered pair to gcd≤q,

    B_q(D,D) = (xy/3)² B(1,1) + O(n^(7/4) log^13(2n)).

Indeed |D|≤τ₃ and |x|,|y|≤1. Two successive row replacements before gating cost O(n q² log²(2n)). To delete gcd>q, bound the absolute contribution by twice the sum over d>q through 2n of (2n τ₃(d)(1+log(2n))²/d)². Use τ₃²≤τ₉ and sum τ₉(d)/d by nine harmonic factors. This costs O(n² log^13(2n)/q). This union bound charges possible overlaps as losses only. No endpoint is credited with multiple cancellations.

Suppose |B_q(D,D)| ≪ n^(2−δ) with one δ>0 and constant for every q,r,s above. Since B(1,1) ≫ n², one obtains |xy| ≪ q^(−2δ)+q^(−1/2) log^7(2q). For each s choose the first crossing of half the signed increment s_s−s_q by s_r−s_q in its direction, taking r=q for zero total. No monotonicity is needed. Each step has size at most 1/q so |x−y|≤2/q. The Lean lemma adjacent yields

    |s_s−s_q|² ≤ 4|xy| + 4/q².

For any 0<η<min(δ,1/4), every partial reciprocal sum in (q,2q] is therefore O(q^(−η)). Partial summation gives O(q^(1−η)) for the unweighted f sum there, uniformly in the endpoint. Summing dyadic intervals and restoring 2 and 3 as above gives ordinary Möbius power cancellation. Conversely such a prefix saving bounds both increments by partial summation and gives a fixed saving in this diagnostic. This proves equivalence at the level of existence of a saving for the diagnostic family only.

**Why the corrected difference is cheap.** Replace T(A,U) by G(A,U) formed by adding the OneProduct ramp s_A a/A on (A,2A] to the long factor. For A,U≤2q in this test, each interval sum of G−f is O(q² log(2n)). Indeed the two length terms ±s_A s_U/3 cancel and the counting error is O(AU(1+|s_A|)). The mixed difference removes the common f identically. Its gated quadratic sum is O(n^(7/4) log^15(2n)) by the same row and divisor estimates, allowing a log per weight. The identical comparison at the actual A=M, U=floor(n^(1/4)) costs O(n M U log⁴(2n)) before gating and O(n² log^15(2n)/U) for deletion, confirming the OneProduct error. SignedArc adds at most 2 at constant-error depth.

This explains why cutoff differences can save a power while losing the very common term needed for W₀. The next test must retain an absolute reference value with its signed cross term. No uniform fixed saving for W₀ follows here.
