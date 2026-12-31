# Local projections at the two product cuts

[Lean](CutProbe.lean) · [Nucleus replay](CutProbe.log) · [Integer replay](probe149.py) · [Complementary blocks](PrimeGram.md)

## What the localization buys

For K(i,a)=1+1{3n² < 2ia ≤ 4n²}, let F(a)=Σ s(i)K(i,a) over a finite set V with |s(i)|≤1. For a≥n positive and gap h≥0,

    |F(a)−F(a+h)| ≤ 4h.

Indeed, for either t=floor(3n²/2) or t=2n² the changing sites satisfy t/(a+h) < i ≤ t/a. The two integer cutoffs differ by at most 2h. Subtraction removes the constant. This bound uses neither a global signed estimate nor any principal window, RH or GRH.

Take disjoint opposite-sign pairs a<b and c<d in the actual population of squarefree sites prime to six in (n,√3 n]. Use gaps divisible by q=3·2^j. The signed pen of each pair vanishes at every q-th root and all earlier conductors by [periodicity](ZoneAlias.lean). For each pair straddle the corresponding diagonal threshold, with ab≤1.5n² and cd≤2n². Require the kernel entries of CutProbe.blind, in particular all four interactions between pairs have K=2. The two self-forms are +1 and −1 and their mutual term is zero.

This geometry is easy for auxiliary probes. For fixed q≥3 choose the first integer strictly above each threshold √1.5 n or √2 n and subtract q for the other endpoint. For sufficiently large n the product stays below the squared threshold since (t+1)(t+1−q)<t² for t large. The cross products divided by n² approach √3. This construction does not ensure squarefreeness or opposite Möbius signs.

Put x=s(a)(F(a)−F(b)), y=s(c)(F(c)−F(d)). Against the full population, the two Gram determinants are

    D+ = W − x²,     D− = −W − y².

Using a pair's complement instead of the full population gives the same determinant by subtracting the first vector from the second. These are two tests of one partition. The four sites are distinct, and no matching capacity is added across conductor runs.

For gaps at most H the additional squares cost at most 16H² each. If H²≤n this puts the determinant estimates at exactly the original scale. Bounds D± ≥ −Cn imply |W|≤Cn. Conversely |W|≤Cn would imply D± ≥ −(C+16)n. The reverse comparison diagnoses the difficulty and supplies no independent proof of either determinant estimate.

## A limitation that persists even for exact readings

Keep every endpoint and every site at which either pair of rows differs. This retains at most 4+8H sites by the two cutoff counts per pair. Make all other signs positive. Both projections are unchanged, including their signs. With M=|V| and e exceptional negative signs, Lean proves that the new total is at least M²−8eM. Thus on dense populations with H=o(n) these two exact readings leave room for quadratic totals. The same reasoning works for any collection whose union of retained sites is o(n). The changed population is an artificial control. It loses multiplicativity and need not preserve the full Fourier data.

## Actual Möbius samples

Run python probe149.py alongside [omegaLocal.py](omegaLocal.py). Search gaps in ascending multiples of q up to floor(√n) and retain the first successful pair of the desired sign at each threshold. All 15 trials with n in {10000,100000,1000000} and q in {6,12,24,48,96} succeeded. These repeated presentations are not independent samples.

    n          q    a        b        c        d        x   y    kept     actual W    control W
    10000     96    12155    12251    14047    14143    4   8     118        1346      6392250
    100000    96   122381   122477   141335   141431   −4  −7     117       15929    708209497
    1000000   96  1224649  1224745  1414123  1414219   −2  −2     124     −115046  71480103102

At the last cutoff the actual determinants are −115050 and 115042. The control preserves the two projections, not the determinants. The obstruction to a direct positivity argument is the uncontrolled complement. The next useful estimate must constrain its arithmetic signs beyond those exposed by the reciprocal cuts.

Nucleus Lean and leanchecker verified the integer cutoff, projection, conditional comparison, kernel-entry algebra, preservation and control lemmas. Probe existence at every scale with actual signs is open. The finite search, auxiliary construction and application to collections are separate from the formal statements.
