# Divisor height, reverse rotation and six Fourier classes

[Lean source](PhaseSix.lean) · [Nucleus replay](PhaseSix.log) · [Integer checks](phase133.py) · [Rank construction](OrientedClock.md) · [Three-tick comparison](TickTriple.md)

## What the viewer measures

For positive d, specialize every prime variable of its factorization monomial to the same complex w. Lean proves

    F_d(w) = ∏ₚ w^vₚ(d) = w^Ω(d)
    F′_d(1) = Ω(d)                  F_d(−1) = λ(d).

Multiplication by a prime raises the height by one. The Liouville sign equals μ(d) on squarefree inputs. For instance λ(900)=1 whereas μ(900)=0.

In the [3D viewer](https://hypatiaa.github.io/FVLT/viewers_latest/fvlt_wild_atoms.html), multiplying the planar coordinates by three gives the sum of third roots at indices i, j+1, k+2 for d=2^i 3^j 5^k. In the basis 1,ω the three directions are (1,0), (0,1), (−1,−1). Lean checks all 27 triples in these coordinates. The origin has height 0 for 1, height 3 for 18,20,30,75 and height 6 for 900. Restoring height alone still leaves four addresses together. Keep the prime exponents. The rendering code is outside the proof.

The pen P(s)=exp(π i s) satisfies P(−s)=conj P(s) and P(s+1)=−P(s). Thus a negative frequency reverses travel. A negative coefficient moves a point to its antipode. Squaring forgets that antipode but keeps the orientation of the imaginary component up to conjugation. For two points the oriented determinant is sin(π(t−s)).

## What survives a complete sweep

Use the ranked clock of OrientedClock with N=6Q ticks and D occupied sites. Use one coefficient per physical site. In each residue class r modulo six put

    f_m = G_(r+6m) = Σ_a c_a z_a^m,    0 ≤ m < Q,
    c_a = g(a) exp(−2π i r J(a)/N),    z_a = exp(−2π i J(a)/Q).

Lean proves the following identities under the root hypotheses below and unit coefficients. Write f_m=x_m+i y_m.

    Σ f_m² = 0                     Σ |f_m|² = QD
    Σ x_m² = Σ y_m² = QD/2         Σ x_m y_m = 0
    Σ f_m conj(f_(m+l)) = Q Σ_a conj(z_a)^l    for every natural lag l.

The negative imaginary part of the last sum measures total oriented parallelogram area at that lag. This is not a topological winding number. Pointwise phase data can still distinguish sign assignments.

**Hand application of the hypotheses.** Each z_a is a Qth root. The tick map preserves equality and reflection of fractional parts. For u(a)=2 log(a/(3^(1/4)n))/log(4/3), equal ticks modulo Q give u(a)−u(b)=j integral, hence (a/b)²=(4/3)^j. The sites are prime to six, so the 3-valuation forces j=0 and a=b. Reciprocal roots would give u(a)+u(b)=j, hence (ab)²=3n⁴(4/3)^j. At 2 this requires j=−2v₂(n), even. At 3 it requires j=1+4v₃(n), odd. This excludes even self-reflection.

## Same measurements, different strip sums

The integer script uses exact rational ordering and prefix sums on the original squarefree sites prime to six in (n,√3 n]. Each ordered term of W=M²+Σ g(a)g(b)[3n²<2ab≤4n²] enters once. Sorting the signs in increasing site order keeps M and all the complete lag sums above.

    n       D      M       actual μ     − first      + first
    900     201   −11           254      −10322       −12234
    2000    447    −7           252      −53824       −56996
    50000 11118   −50          6215   −34868413    −35382177

**Hand obstruction for arbitrary sign arrangements, even at the actual M.** For all sufficiently large n choose m proportional to n with m≤D/16, taking m distinct sites in each of A=(n,1.05n] and B=(1.26n,1.32n]. Each interval of length H has H/3+O(1) integers prime to six. Removing multiples of prime squares p² with p≥5 costs at most (H/3)Σ_{j≥5}j⁻²+O(√n), with the sum at most 1/4. Only B×B meets the strip among these two blocks, and it lies wholly inside it.

If |M|≤D−2m, give A and B opposite constant signs with either orientation equally likely. Assign the remaining R=D−2m sites uniformly with sum M, independently of that orientation. Parity is automatic. Cross terms with the remainder average to zero. Its distinct-site expected product is (M²−R)/(R(R−1)), at least −1/(R−1). Thus the expected W is at least M²+m²−R, giving a quadratic example. Otherwise fewer than m sites have the minority sign. Relative to all equal signs at most 2mD ordered terms change by at most four each, leaving W≥D²−8mD. This argument assigns each site once and spends no matching capacity. It does not convert ordered pairs into an endpoint-disjoint matching.

**Open arithmetic step.** The full Fourier weights are 4/3 at zero and sin(πk/3)cot(πk/N)/N elsewhere, multiplying Re(G_k²). By the checked centering identity any constant per residue class can be subtracted. The weight variation within each class, including the exceptional zero tick, still needs a uniform signed estimate for actual Möbius weights. No bound on the original form, principal window, RH or GRH was assumed. The rearrangements refute inference from these summaries alone and leave the arithmetic problem open.
