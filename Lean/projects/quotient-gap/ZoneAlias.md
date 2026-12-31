# What the periodic zone readings miss

[Lean](ZoneAlias.lean) · [Nucleus log](ZoneAlias.log) · [Integer controls](alias145.py) · [Three zones](CutOrder.md) · [Progression input](AnalyticPass.md)

Take V the squarefree integers prime to six in (n,√3 n], with actual signs μ. Use the ordered quadratic form W with K=1+[3n²<2ab≤4n²]. Keep the complex Fourier samples Σ g(a) exp(π i s a) separately in every diagonal zone, for all s=2h/q and q=3·2^j, j≥1. This includes all divisors of q, the constant and both orientations. It is the physical position clock, not the ranked logarithmic clock.

## Construction

In units of n take A=(1.01,1.05], B=(1.14,1.18], C=(1.23,1.26], D=(1.35,1.39]. A,B lie in the low zone and C,D in the middle. Swap a positive sign in A with a negative sign in B only at equal residues modulo q. Repeat disjointly m times. Independently make k disjoint swaps from C to D with the same direction or the reverse. All endpoints in each control are distinct. The different controls are alternative assignments on the same sites, not successive purchases of cancellation.

Each zone-residue sum is unchanged, hence also every complex reading above. Only B times D earns the product bonus across the two moves. With f,g the changes and σ the second direction, polarization gives

    W(μ+f+g) − W(μ+f) − W(μ+g) + W(μ) = 8σmk.

Indeed each directed swap changes the weights by −2,+2. The mixed rectangle of K is one and both orders occur. For the negative orientation exchange C,D or negate the second change. The changes are not new Möbius functions. They need not respect the prime growth law or be attainable by complementary removals.

## Exact examples

Run python -B alias145.py beside omegaLocal.py. Within each residue the script zips eligible sites in ascending order and checks every zone-residue sum as an integer. W is evaluated by integer cutoffs and prefixes.

    n       q     actual W     both forward   second reversed
    5000    96       −488             1632             −1992
    100000  96      15929          2052569          −2103311
    100000  768     15929          1429673          −1361368
    1000000 96    −115046        211231562        −210703982

At one million and q=96, m=5982 and k=4596 or 4523. The mixed differences are 219946176 and −216452688. No phase precision or floating-point tolerance is involved.

## Growing the sampled family (hand proof)

For every fixed B₀>0 take q=3·2^j with j≥1 and q≤(log n)^B₀. On each reduced residue class, in an interval of length ℓn as above the squarefree count is

    (9/π²) ℓn/q + O(√n).

Expand the squarefree indicator over square divisors. Only divisors coprime to six enter, and each square is invertible modulo q. Counting one progression per divisor up to √(2n) and extending the convergent series yields the uniform error. The Euler product removes 2 and 3.

Use the Möbius case of [Matomäki et al., Lemma 3.2 and (3.1), p. 27](https://arxiv.org/pdf/2411.05770v2#page=27) at frequency zero, as in AnalyticPass. Any prefix of a residue slice is an arithmetic progression inside (n,2n]. Partial summation removes the reciprocal weight. Taking the lemma exponent sufficiently large gives O_H(n/log^H n) on each slice for every fixed H. With H>B₀ this is o(n/q). Hence both signs have asymptotically half the class count, uniformly. Summing the smaller available counts over φ(q)=q/3 gives

    m ~ (3/π²)·0.04 n/2,    k ~ (3/π²)·0.03 n/2

in either direction. Linear terms against actual μ cost O_H(n²/log^H n) by the same bound on the two reduced classes mod six since each kernel section is a constant plus an interval. This includes W(μ). The self-forms of the changes vanish since K is constant within each of the two zones and each change sums to zero. Therefore W(μ+f+g)=8σmk+o(n²). The controls have opposite quadratic responses with identical sampled data. No original linear bound, principal window, RH or GRH is assumed.

## A measurement that separates these controls

The directed low move changes Σ a g(a) by at least 0.18nm. This is the derivative at zero of the low-zone pen divided by π i. The middle moment similarly detects its orientation. These measurements separate the constructed controls, without giving a general estimate. The missing analytic step is to constrain spatially localized signed readings of the true sequence. Positivity based only on the listed periodic readings and support cannot distinguish the controls.

Lean checks the root-of-unity equality, product rectangle, polarization, forward mixed identity under the Move hypotheses, spread and moment inequalities. The interval placement, asymptotics, orientation reversal and derivative interpretation are hand arguments. The experiment checks actual support and disjoint swaps. Uniform O(n) for actual μ remains open.
