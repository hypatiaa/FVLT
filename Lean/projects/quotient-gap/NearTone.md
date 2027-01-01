# What nearby same-direction frequencies cannot hide

[Finite algebra](NearTone.lean) · [Nucleus replay](NearTone.log) · [Synthetic check](near193.py) · [Strip residues](StripResidues.md) · [Scale estimates](ScaleTone.md) · [Finite leading line](DoubleTone.md)

**Proposed converse by hand, for review.** A fixed power saving for the actual full sum would force the zeros of ζ to recede from every fixed multiple of the Korobov–Vinogradov boundary. The argument allows arbitrarily close and multiple zeros in that region. It uses a bounded zero count there, with multiplicities. It gives no fixed power saving and asserts no zeros in that region.

## Quantifiers

Write W₀(n) for the unnormalized ordered sum over n<x,y≤√3 n of f(x)f(y) times 1+1{3n²<2xy≤4n²}, where f(x)=μ(x)1{gcd(x,6)=1}. Define

    C = liminf (1−β)(log T)^(2/3)(log log T)^(1/3)
        over nontrivial zeros ρ=β+iT with T→+∞,
    U(n) = (log n)^(3/5)/(log log n)^(1/5),
    R = liminf log(n²/|W₀(n)|)/U(n) over integer n→∞.

A zero value of W₀ contributes +∞. Put m=(5/2)(4/3)^(3/5). The proposed relation in the extended reals is

    R = m [(5/3)^(1/3) C]^(3/5).

The lower bound on R is [ScaleTone](ScaleTone.md) with any fixed positive constant less than C in place of 1/48.0718. Indeed the definition gives that eventual zero-free width, exactly the input used for the right edges. The other inputs are unchanged. This also handles C=∞. A fixed power saving implies R=∞. The reverse implication from R=∞ to a fixed power saving is not available.

The substantive direction is R at most the displayed quantity for finite C. Here is the stronger scale-local assertion used to prove it. On any sequence of zeros with T→∞ and bounded normalized deficit, put

    δ=1−β,   X=log T,   L=3X/(4δ),   N=exp L.

Then for all sufficiently large members of this sequence there is an integer n in [N,eN] with

    |W₀(n)| ≥ N² T^(−5/2) (log T)^(−O(1)).

All constants may depend on a fixed upper bound on the normalized deficit. The comparison uses no assumed W bound, principal window, RH or GRH. No endpoints are allocated to pair cancellations. The original diagonal, both orders and all cross terms remain present.

## External input and common contour

Use [Bellotti's zero-free region and growth estimate, Theorems 1.1 and 1.3](https://arxiv.org/pdf/2306.10680#page=2) and the [bounded count, Theorem 1.2 of the 2025 preprint](https://arxiv.org/pdf/2508.02041#page=2). We use N(σ,H) with multiplicities. The local disk bound in [Lemma 2.4](https://arxiv.org/pdf/2508.02041#page=4) also controls multiplicities at this scale: at any included ordinate t the deficit is O((log t)^(−2/3)(log log t)^(−1/3)), and the local logarithmic derivative counts repetitions. In particular δ is comparable to X^(−2/3)(log X)^(−1/3). For every fixed K the zeros with deficit ≤Kδ through height 4T^8 are bounded in number, uniformly along the sequence. Indeed Kδ (log(4T^8))^(2/3)(log log(4T^8))^(1/3) is bounded. The constants need not be small.

Use [StripResidues](StripResidues.md) with the following margins. For D(s)=1/[ζ(s)(1−2^(−s))(1−3^(−s))] shift truncated Perron from 1+1/L to a line between 1−8δ and 1−7δ, at height Y between T^8 and 2T^8. Choose the line and horizontal ends at coordinate distance ≥10/L from all zeros of deficit ≤100δ through 4T^8. This is possible because δL→∞ and the count is bounded. Let Z be all zeros crossed, counted with multiplicity. It contains ρ and its conjugate. D has a removable zero at 1.

On these sides and the boundary of the union of disks of common generic radius between 1/L and 2/L centered at Z, D is O(X^K₁) for some fixed K₁. To see this, center a disk at 1+12δ+it for each height, using the regularized ζ(s)(s−1)/(s+1). Take radius between 30δ and 32δ excluding boundary zeros, and divide by the disk Blaschke factors of its zeros. The upper log modulus on the boundary is O(log X) by the growth estimate since δ^(3/2)X=O(1), Euler summation on the right and compactness at bounded height. At the center the Euler product gives a lower bound ≫δ for the regularized modulus. Removing the factors only raises that modulus there. Harnack on the inner 23δ disk gives a polynomial inverse for the zero-free quotient. Restoring boundedly many factors costs only powers of X at distance ≥1/L from all zeros. The local Euler factors cost O(1). Include holes with negative orientation. This contour procedure never bounds individual reciprocal derivatives by a spacing assumption.

Perron for half-integer endpoints up to e√3 N and at least N−1 has truncation cost O(NL/Y). The horizontals cost O(N X^K₂/Y), and the left integral costs O(N X^K₂ exp(−7δL)), absorbing log Y into X^K₂. Therefore on any subinterval of [N,e√3 N] the signed atoms can be replaced with discrepancy O(N X^K₃ T^(−21/4)) by the continuous density

    g(x)=Σ_{ρ' distinct in Z} Res_{s=ρ'} D(s) x^(s−1).

This follows by subtracting the two endpoint formulas. The total length of the oriented boundaries is O(1/L), bounded by the sum of circumferences of the bounded number of disks. On them |x^(s−1)|≤exp(2(L+2)/L) for x in the band. The residue theorem thus bounds the density collectively by X^O(1), including when disks overlap. This also covers the cost of moving a half-integer endpoint by at most one. No termwise estimate for 1/ζ′ is needed. Each kernel row is two intervals. If ν is the atomic measure, λ the replacement and E the interval error, expand the difference as B(ν−λ,ν)+B(λ,ν−λ). Its magnitude is at most 2E times the sum of the two total variations. Their O(N X^O(1)) bound gives total error O(N² X^O(1) T^(−21/4)) for every n in the window. This is smaller than the claimed signal.

## Keep close poles together

Argue by contradiction along a sequence where the scale-local lower bound fails. After passing to subsequences fix the size of the zero list, all multiplicities and the index of the chosen zero. Every absolute ordinate tends to infinity by nonvanishing on the one-line and compactness. For each pair pass to a further subsequence so the ordinate difference converges or tends to infinity in modulus. Group together exactly the bounded differences. This gives finitely many groups of bounded diameter along the subsequence. Distinct groups have diverging distances. Choose representatives γ_j from their ordinates, with conjugate groups reflected.

Write the contribution to g(exp(L+z)) from group j as exp(iγ_j z) P_j(z), where

    P_j(z)=Σ Res D(s) exp((s−1)L) exp((s−1−iγ_j)z).

Its constant coefficient differential equation has characteristic roots ρ'−1−iγ_j with multiplicities. All are bounded and their limiting real parts vanish. Put a_j=sup_{0≤z≤1}|P_j(z)|. All derivatives of each fixed order on any fixed compact interval are O(a_j). Indeed the companion matrices stay in a compact set. If unit initial derivative vectors could give supremum tending to zero, a subsequence would converge to a limiting solution vanishing throughout [0,1] with nonzero initial vector, impossible. Matrix exponentiation gives the derivative bounds on larger intervals. This argument includes coalescing roots.

In the group containing the chosen ρ apply the operator

    ∏_{ρ' in group, omitting just one copy of ρ}
        (d/dz − (ρ'−1−iγ_j))

at z=0. It multiplies the residue integrand by ∏(s−ρ'), leaving just one simple pole at ρ. The answer is exp((ρ−1)L)/H(ρ), where H is ζ(s)(1−2^(−s))(1−3^(−s)) divided by the product (s−ρ') over the whole group with multiplicities. Its modulus at ρ is at most a power of X: take a circle about ρ of radius between 1/L and 2/L avoiding the finitely many group root radii by ≫1/L, use the growth estimate there and the maximum modulus principle inside. This is an upper bound for the analytic denominator H. Tiny pole separations do not enter. The operator coefficients are bounded along the subsequence. Thus

    a_j ≫ X^(−O(1)) exp(−δL),
    M = max_j a_j²/|γ_j| ≫ X^(−O(1)) T^(−5/2).

To see the differential identity explicitly, each factor applied inside the finite residue sum multiplies by (s−1−iγ_j)−(ρ′−1−iγ_j)=s−ρ′. Thus even if the selected root has multiplicity k, precisely k−1 copies of its factor occur in the operator. This avoids division by the separation of two roots. The artificial example D(s)=1/[(s−ρ)(s−ρ−ih)] gives the envelope (exp(ihz)−1)/(ih) after removal of the common exponential. Applying d/dz−ih gives exactly one even as h tends to zero. The example can vanish at a single scale.

The power of X needed here can be fixed before subsequence selection, from the original zero count and growth bound. Constants depending on the limiting group diameters are absorbed by one spare power of X. More explicitly, if the asserted estimate failed for all exponents one could first take a sequence losing arbitrarily many powers of X, which already suffices for contradiction.
## The two moving edges

Set n=exp(L+z), 0≤z≤1, l=log √3, a=log(3/2), b=log 2. Write x=n exp u, y=n exp v. On [0,l]² the weight is 1+1{a<u+v≤b}. Divide the continuous form by n². Group j contributes to one coordinate the factor

    exp(iγ_j z) exp(iγ_j u) exp(u) P_j(z+u).

The following estimates are uniform on 0≤z≤1, with constants allowed to depend on the chosen subsequence. In a pair j,k put G=max(|γ_j|,|γ_k|), D₀=|γ_j−γ_k|. The constant weight costs O(a_j a_k / |γ_j γ_k|) by one integration by parts in each variable. For the strip integrate in the coordinate with frequency of size G, say v, twice by parts. The second integration and remainder are O(a_j a_k/G²). Horizontal boundary segments in the first integration gain another 1/|γ_j| by integration in u. The two sloping segments have phase (γ_j−γ_k)u apart from a constant factor. Their cost is O(a_j a_k/[G(1+D₀)]) by one integration in u when D₀≥1. There are only finitely many segments, and the derivative bounds above apply. Because a_j a_k ≤ M sqrt(|γ_j γ_k|), every pair of different groups costs o(M), including opposite orientations. For equal groups only the sloping boundaries can remain.

For j=k the first boundary terms, including the outer phase, are exactly

    exp(2iγ_j z)/(iγ_j) times
    [ 2 exp(iγ_j b) ∫_{b−l}^l P_j(z+u)P_j(z+b−u)du
      − (3/2) exp(iγ_j a) ∫_0^a P_j(z+u)P_j(z+a−u)du ].

Both integration lengths equal a. Normalize P_j by sqrt(M |γ_j|). The resulting functions have norm at most one on [0,1] and one fixed group has norm one after a subsequence. Extract limits in C² on [0,1+l] by the companion matrix argument. Also extract unit limits for both boundary phases. Each limiting function is a finite sum of polynomials times exp(iηz) with real η. At least one is nonzero.

For such a function take its largest frequency η and the leading coefficient c≠0 of the polynomial of degree k there. Only this frequency paired with itself produces 2η. The coefficient of z^(2k) at 2η in the limiting bracket is

    a c² [2 U_b exp(iηb) − (3/2) U_a exp(iηa)],     |U_b|=|U_a|=1.

Its modulus is at least a |c|²/2. Distinct exponential polynomials are linearly independent in the sense that a sum with distinct frequencies cannot vanish on an interval unless all its coefficient polynomials vanish (apply the other characteristic factors). Thus this bracket has strictly positive squared integral. The argument uses the unequal weights of the actual edges and does not require a lower bound on a preselected phase.

After division by M the whole form is now a finite sum of exp(2iγ_j z) times these limiting brackets and constant factors of modulus one, up to uniform o(1). Its squared integral tends to the sum of the squared integrals, by integration by parts on each cross term with diverging frequency difference. This proves a lower bound by a positive constant on the supremum along the subsequence. No individual rotation was used as a surrogate for the whole form.

The discrete comparison above costs o(M) in these units. Rounding a real n to an integer inside the window changes the unnormalized atomic form by O(N): only O(1) sites enter or leave, and on each shared row each reciprocal cutoff moves by O(1). Since L/X tends to infinity this is negligible compared with N² M. This contradicts the proposed failure and proves the scale-local statement.

## Returning to the exponent

Choose the sequence attaining finite C in the limit. Then log L is asymptotic to (5/3)log X and

    L ~ (3/(4C)) X^(5/3) (log X)^(1/3),
    U(N) ~ (3/(4C))^(3/5) (3/5)^(1/5) X.

For the integers just found the numerator in R is at most (5/2)X+O(log X), and U(n) is asymptotic to U(N). Substitution gives the claimed converse.

In particular a uniform power saving would imply that for **every** fixed A>0, eventually no zeros have 1−β ≤ A (log T)^(−2/3)(log log T)^(−1/3). This is a necessary condition. It is weaker than a fixed zero-free strip. Neither this condition nor its failure is inferred here for the actual zeros. An argument relying only on cancellation among these bounded groups cannot bypass this test.

## Verification boundary

The analytic converse and its dependence on the cited zero count are hand work for review. The Lean module checks ten finite identities and inequalities including the two edge weights, extreme-frequency uniqueness, the ordered top sum and its strict nonvanishing, a product identity, a shift estimate, a cross bound, a complex norm identity and the exponent arithmetic. It does not formalize the Perron argument, the bounded zero count, the differential operator, compactness or the theorem as a whole. The Python illustration uses artificial poles. No actual zeros are inferred from that test.
