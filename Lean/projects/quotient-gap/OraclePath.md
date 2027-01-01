# From the two GeoGebra pens to the arithmetic strip

[Factorial Oracle source and proof](../factorial-oracle/README.md) · [Original pair lemmas](GramReturn.lean) · [Nucleus replay](GramReturn.log) · [3D atoms](https://hypatiaa.github.io/FVLT/viewers_latest/fvlt_wild_atoms.html) · [Combined instrument](https://hypatiaa.github.io/FVLT/viewers_latest/fourier_viewer_comb-hopf_v0_4_19.html)

[Reproduce the XML, period counts and 3D collision](oracle197.py)

## Begin with the original file

The defining expressions in the published [Factorial Oracle.ggb](../factorial-oracle/Factorial%20Oracle.ggb) give

    n₇ = ϕ₃ − ϕ₁,     N = n₃ = n₁! − n₇,     A = (n₆ N)^α
    k₁ = N t₁ − t₂,   k₂ = N t₁ + t₂
    zⱼ(s) = A exp(π i kⱼ s/N),      z₀ = z₁ + z₂.

Assume N positive and A defined. For the sum the common carrier remains, giving 2A exp(π i t₁ s) cos(π t₂ s/N). For A nonzero, retaining both pen readings permits a second measurement,

    U(s) = z₂(s)/z₁(s) = exp(2π i t₂ s/N).

This ratio is a derived measurement. The input to it is the pair. The sum alone generally loses the separate pens. The shared carrier and radius disappear in the ratio. Reversing the order conjugates U. This holds for real s before sampling.

## The clock determines which atom is accessible

For integer spacing t₂ and integer ticks, the first positive return occurs at D=N/gcd(N,|t₂|), since N divides t₂ s precisely when D divides s. The powers U(s)^j for 0≤j<D generate all the characters of the D-clock, possibly permuted. These are constructed powers, not extra observed pens. If only every b-th tick is sampled the effective clock instead has size N/gcd(N,|bt₂|).

The published file is saved at N=24, t₂=1, s=2. The generator at tick 1 has order 24, the saved value at tick 2 has order 12. As a separate test set N=6 and t₂=6. The integer samples of U are all 1 even though U varies between ticks. To obtain Div(900) directly in this construction choose N=900 and unit spacing. With spacing 6 the accessible clock instead gives Div(150). Keep the original N and the measured D in separate fields.

## From a clock to a 3D divisor atom

For each j the exact period d=D/gcd(j,D) is its address. There are φ(d) modes at d. Collect periods dividing d to get a subgroup of size d. Inclusion makes the divisor order. Its covering edges multiply by one prime. Every path along covers from 1 to d has length Ω(d). This explains why the third coordinate is intrinsic to the labelled order even when the picture overlaps.

For D=∏pᵢ^aᵢ and d=∏pᵢ^bᵢ the positive-winding coordinates in the 3D viewer, before camera transforms, are

    X+iY = Σⱼ exp(2π i j/m) [exp(2π i bⱼ/(aⱼ+1))−1]/(aⱼ+1),
    Z = Σᵢ bᵢ.

Here m counts distinct primes, indices start at zero and j is the prime index. The local cycles aᵢ+1 describe the exponent box. They need not equal Fourier periods. The angular anchors and radii are rendering choices. At D=900 the divisors 18,20,30,75 have identical planar origin and height 3, yet only 30 is squarefree. [PhaseSix](PhaseSix.md) checks the collision. Their μ readings are 0,0,−1,0. A 3D point alone cannot carry that information.

## The same incidence operator performs both constructions

Sum all modes with periods dividing d. The result at integer s is d times the indicator that d divides s. Write c_d(s) for the sum at exact period d. Then

    Σ_{a|d} c_a(s) = d 1{d|s},   so   c_d(1) = μ(d).

On each prime chain the cumulative sum is undone by the first difference. On the exponent box the tensor product of those differences has entries μ(d/a) when a divides d, zero otherwise. Indeed a jump of two or more in any coordinate contributes zero. Every single step contributes −1. Equivalently the matrix entry is the period-(d/a) shell at tick one. This is the inverse R in [WeilGram](WeilGram.md).

To pass to all integers, use a compatible family of atoms. For the finite band take D to be the least common multiple of the positive integers through √3 n coprime to six, as a mathematical construction only. Restrict its divisor order to those same integers. They are closed under taking divisors, so all intervals below each retained vertex survive and the inverse entries agree. There is no need to build that large clock. Each retained d is one arithmetic site, not φ(d) independent endpoints. This step explains why a single fixed Div(900) does not by itself contain the asymptotic problem.

## Where Riemann enters

On this restricted order the first inverse column is f(d)=μ(d)1{gcd(d,6)=1}. The unnormalized ordered form W₀=fᵀKf uses the band n<x,y≤√3 n and the weight 1+1{3n²<2xy≤4n²}. Its extra input is the product cutoff in the integer labels. The geometry alone supplies no size estimate for this form.

The Dirichlet series of these compatible first columns is the reciprocal of ζ(s)(1−2^(−s))(1−3^(−s)) for Re s>1. The variable s here is the complex Dirichlet argument, distinct from the real pen parameter. [What the global determinant would prove](GramReturn.md) explains how a sufficiently strong two-scale estimate would imply a zero-free strip. The diagonal W₀ and RH are not identified. Independent cancellation remains open.
