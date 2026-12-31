# The two sloping edges of the original product strip

**Hand argument for review.** Return to the full unshifted W. An average over the prime grids in [PrimeStart](PrimeStart.md) controls selected tails. It cannot just be added back: the sum of the individual absolute budgets loses the number of grids and misses frequencies without a selected prime divisor. Here we instead keep the original physical product kernel throughout.

## Result

Use f(a)=μ(a) on n<a≤√3 n with gcd(a,6)=1, zero elsewhere. Let W sum f(a)f(d) times 1+1{3n²<2ad≤4n²} over ordered pairs. Let L=log n, U=L^(3/5)(log L)^(−1/5), c=1/48.0718, and B>1 solve B=c L B^(−2/3)(log B)^(−1/3). Then B/U tends to A=((5/3)^(1/3)c)^(3/5).

For every fixed ε>0 the construction below gives

    W = E + Oε(n² exp(−(h−ε) B)),    h = 5(2/3)^(3/5).

Here E keeps only interactions between nearby zero clusters of the same sign of imaginary part, including self-interactions, on two sloping edges. There are O(1) cluster pairs, with no assumption about simplicity or individual derivatives. This improves the exponential threshold on the U scale to hA ≈ 0.42516 for the remainder only. The previous full threshold of about 0.32221 remains in force. No original bound, principal window, RH or GRH is assumed. This is neither a linear error nor a proof that any exceptional zeros exist.

## A uniform prefix by residues

Write D=B/L, T=exp(6B), and

    R(s)=1/[ζ(s)(1−2^(−s))(1−3^(−s))].

There are boundedly many zeros counted with multiplicity in Re s ≥ 1−50D, |Im s| ≤ 4T. Indeed 50D (log(4T))^(2/3)(log log(4T))^(1/3) tends to 50·6^(2/3)c, so [Bellotti, Theorem 1.2](https://arxiv.org/pdf/2508.02041#page=2) applies with a larger fixed constant and reflection. Also [Bellotti, Theorem 1.3](https://arxiv.org/pdf/2306.10680#page=3) and compact-height nonvanishing give 1−β ≫ D for every such zero β+iγ. All claims here concern sufficiently large n.

Choose a left edge σ in [1−6D,1−5D] separated by at least 10/L from these real parts and a height Y in [T,2T] with ±Y separated by at least 10/L from these ordinates. This is possible by the count and DL→∞. Around the distinct zeros to the right of σ up to height Y in absolute value take the union of disks of a common generic radius between 1/L and 2/L, avoiding tangencies. Its connected components give clusters. Let Γ_i be each positively oriented boundary, including negatively oriented holes. Their total length is O(1/L), diameters O(1/L), and the construction respects conjugation. All lie strictly within the Perron rectangle with right edge 1+1/L.

**Reciprocal bound.** Throughout that rectangle at distances ≥1/L from every zero, |R(s)| ≤ L^C for a fixed C. At ordinate v use center 1+10D+iv. In the disk of radius 30D divide Z(s)=ζ(s)(s−1)/(s+1) by the product of (s−ρ) over zeros within 26D of the center, with multiplicity. On the outer circle each removed factor has modulus at least 4D. The maximum modulus principle bounds the quotient by L^C throughout: [Ford, Theorem 1](https://arxiv.org/pdf/1910.08209#page=1) gives this for Z on the left since D^(3/2) log T is bounded, elementary Euler summation does so on the right, and bounded heights use compactness. The quotient is nonzero inside radius 26D. At the center its logarithm can be chosen O(log L) by the Euler series and the bounded number of removed factors, each at distance at least 10D. Borel–Carathéodory on radii 25D and 17D bounds that logarithm in modulus by O(log L) on the inner disk. Restoring the factors costs at most another power of L away from the zeros. The two extra Euler corrections are bounded. This proves the bound in particular on the outer rectangle and every Γ_i.

By truncated Perron, uniformly for n≤x≤√3 n,

    Σ_{a≤x, (a,6)=1} μ(a) = Σ_i ∮_{Γ_i} R(s) x^s/s ds/(2πi) + O(n L^C exp(−5B)).

Use floor(x)+1/2 first, with truncation cost O(n L/Y) as in [TwoTwists](TwoTwists.md). The horizontal sides cost O(n L^C/Y), the left side O(n L^C exp(−5B)) after integrating the denominator. The pole of ζ gives a removable zero. Replacing the half-integer by x in the residues costs L^C by differentiation on the contours. There is no lower bound on |ζ′(ρ)| in this argument.

Subtract the prefix at n. The resulting measure on (n,√3 n] has a continuous approximation with density

    g(x)=Σ_i ∮_{Γ_i} R(s) x^(s−1) ds/(2πi).

Its total variation is O(n L^C). For fixed first coordinate the kernel in the other is a constant plus one interval, so the prefix discrepancy costs O(n L^C exp(−5B)) uniformly per row. Replace one measure at a time, using total variation of the other, first discrete and then continuous. The total error is O(n² L^C exp(−5B)). This accounts for the diagonal and all cross terms with no endpoint matching.

## Exact strip calculation

Put l=log(√3), a=log(3/2), b=log 2, and I(s;r,u)=∫ from r to u of exp(sv) dv, defined by continuity at zero. For a kernel function K define

    C_ij(K) = ∮_{Γ_i} ∮_{Γ_j} R(s) R(t) n^(s+t) K(s,t) dt ds/(2πi)².

Changing variables to log(x/n), log(y/n) gives the continuous form Σ_ij C_ij(K), with

    K(s,t) = I(s;0,l) I(t;0,l) + J(s,t),
    J(s,t) = ∫∫ exp(su+tv) du dv over [0,l]² with a<u+v≤b.

Split the u interval at b−l and a. Then J=H+V where

    H(s,t) = [exp(tb) I(s−t;b−l,l) − exp(ta) I(s−t;0,a)]/t,
    V(s,t) = [exp(tl) I(s;0,b−l) − I(s;a,l)]/t.

H keeps the two sloping edges. Put H₀(s,t)=(H(s,t)+H(t,s))/2. By symmetry replacing H by H₀ in the ordered sum is exact. With y=Im s, z=Im t, the constant kernel and V cost O(1/[(1+|y|)(1+|z|)]). Each oriented H costs O(1/[(1+|z|)(1+|y−z|)]) in the displayed order.

Choose one representative zero per cluster, conjugately, and call its ordinate γ_i. **Define E** as the sum of C_ij(H₀) over ordered pairs with γ_i γ_j>0 and |γ_i−γ_j| ≤ exp(B). This is real by conjugation. No absolute values are taken inside E.

## Error budget

Write x_i=log|γ_i|/B. The zero-free input gives 0.01 ≤ x_i ≤ 6.1 eventually and L(1−Re s) ≥ (x_i^(−2/3)−o(1))B on Γ_i, uniformly. Indeed the zero-free width at exp(0.01B) exceeds 6D, and the contour diameter costs O(1) in the exponent.

The constant and vertical terms cost at most n² exp(−(h−o(1))B) since twice the minimum of x+x^(−2/3) is h. Opposite signs or absolute heights separated by a factor of at least two give the same bound for H in either order, since |y−z| then dominates the larger height. In the remaining excluded pairs the absolute heights are comparable, so x_i=x_j+O(1/B). Their separation exceeds exp(B) up to O(1/L), giving exponent at least

    1 + min_{x>0}(x+2x^(−2/3)) = 1 + (5/2)(4/3)^(3/5) > h.

Polynomial logarithmic factors cost exp(o(B)). This proves the stated remainder bound. Without the separation gain the last minimum alone is the old full exponent, explaining precisely where the estimate stops.

## Equal lengths and unequal amplitudes

Both sloping edges have projected length a because 2l−b=a. For s=t,

    H(s,s) = a [2^s − (3/2)^s]/s,
    V(s,s) = [2^s − 2·3^(s/2) + (3/2)^s]/s².

For a single simple zero ρ in an isolated cluster its self-term is n^(2ρ) H(ρ,ρ) (Res R at ρ)². The modulus of the bracket in H is at least 2^Re(ρ)−(3/2)^Re(ρ)>0. The conjugate self-term doubles the real part, which can vanish as a phase projection. A nonzero complex coefficient is no lower bound for W. The outstanding issue is quantitative control of the actual signed sum E. Even eliminating E would still leave a remainder much larger than n.
