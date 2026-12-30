# Which part of the Alpöge average crosses the Helix bridge?

[Lean](GaussShift.lean) · [Nucleus replay](GaussShift.log) · [Exact cases](gauss.csv) · [Reproduction](gauss_check.py) · [Helix bridge](AxisDepth.md)

**Finding.** The parity projection transfers. Each projected signed ratio has a uniform linear bound. Exact isolation of the principal character fails on this direct strip family. The required estimate on the combined signed discrepancy is open.

## Source audit

Read at TomasOrtega/RH commit a6ac91a412dcbaab31801355ec5707024a71bf65. These are comparisons of source statements and proof steps. The new Lean file imports the FVLT bridge and Mathlib, with no invocation of a principal window, RH or GRH.

* [Finite character interface](https://github.com/TomasOrtega/RH/blob/a6ac91a412dcbaab31801355ec5707024a71bf65/extracted/lean/src/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DirichletCharFiniteFourierTransformPropertiesStatement.lean#L10) matches the [pen variant](../pen-gauss-joint-433/VariantDirichletProps.lean#L74). The displayed prime-modulus clause gives nonvanishing and covariance. It does not state a square-root bound for a masked pair sum.
* [avgMF, lines 20–42](https://github.com/TomasOrtega/RH/blob/a6ac91a412dcbaab31801355ec5707024a71bf65/extracted/lean/src/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/FrobeniusHodgeTateLaws/AvgMF.lean#L20) expands a parity filter with coefficient (1−θ(−1)ν(−1))/φ(q). For θ odd this selects even ν. The final reduction to one summand uses hE.kill on the other modular forms of the relevant parity. Our character twists are finite weighted pair sums. We have no such vanishing hypothesis here.
* [ch_core, lines 343–351](https://github.com/TomasOrtega/RH/blob/a6ac91a412dcbaab31801355ec5707024a71bf65/extracted/lean/src/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/ChCore.lean#L343) requires host data, scale conditions and shift estimates. Its output retains a positive epsilon loss and SigA. Substituting x=n² in the displayed power leaves n^(1+2(C+3)ε), even before the remainder. No uniform endpoint estimate follows by setting ε to zero.

## Exact transfer

Let H=floor(√3 n), V the D squarefree integers coprime to six in (n,H], and q the smallest power of two strictly greater than 2H. Assume n≥2. All sites are units. Write

    K(a,b)=1+[3n²<2ab≤4n²],     g(a,b)=μ(a)μ(b)K(a,b),
    T(χ)=Σ g(a,b) χ(a⁻¹)χ(b),  W=T(1),   A=Σ g(a,a).

The sum is over ordered pairs in V. Orthogonality gives

    Σχ (1+χ(−1))χ(a⁻¹)χ(b)=φ(q)([a=b]+[a=−b mod q]).

The second indicator vanishes since 0<a+b<q. Thus the average over the m=φ(q)/2=q/4 even characters equals A, between D and 2D. This is an unconditional O(n) average. Writing R for the sum over the other even characters,

    W + R = m A,           Helix measurement at zero + 4R = 4m A.

The Lean theorem helix uses the unnormalized parity weights, so its erased sum is 2R. It invokes AxisDepth.recover directly. The identity holds for arbitrary depth labels. The principal character here means the identity in a finite character group. No principal-window result is being assumed.

## A uniform obstruction on the actual weights

For n≥48, counting residues 1 and 5 modulo six gives 3D≤H−n+6. Since 4H≤7n this yields 6D≤H. Also φ(q)>H. The elementary |W|≤2D² and A≥D give

    2R = φ(q) A − 2W ≥ 6D² − 4D² = 2D².

Consequently R≥D² and the other even terms cannot all vanish for D>0. This is specific to the proposed transfer. It says nothing adverse about the original modular-form hypothesis. The missing estimate is |R−mA|=O(n). A bound on R alone ignores its required main term. Rewriting this discrepancy as W is an equivalence, not an independent argument.

## A linear estimate for every shift

Index the unit ratios b/a modulo sign. For a class t, retain the pairs with b=±ta modulo q. For each a there is at most one b since both candidate representatives lie below q/2. Inverting t gives the analogous column statement. Hence the signed contribution S(t) has |S(t)|≤2D uniformly, including at the strip boundaries. The same proof works with any mask of magnitude at most two. There is a unique class for each ordered pair and S(t)=S(t⁻¹) by exchange.

This partitions the products once. It does not create independent matching capacity for a site across different shifts, or for its row and column roles. Even within one shift a vertex can be the head of one directed edge and the tail of another. No matching credit is taken. The separate character readings are alternative tests of the same data.

There are m classes and W=Σ S(t). Bounding each by 2D loses a factor of order n when summing. The useful next test is to subtract the diagonal A before grouping the nonidentity classes and seek an aggregate bound on their signed contribution. The simple even-character projection already controls the diagonal exactly.

## Integer checks and scope

The script enumerates all ordered pairs at eight cutoffs and indexes the unit classes by powers of 5 modulo sign. It checks the enumeration covers every unit, tests inverse symmetry and row uniqueness, and computes the complementary character sum by complete geometric sums. It checks one nonprincipal even twist independently using the signs at residues ±1 versus ±3 modulo eight. No floating point phases are used.

At n=900, A=W=254 while R=259842. At n=4096, A=1149 and W=−73. Equality with the mean at the first cutoff does not persist.

Lean checks finite orthogonality, no wrap, the weighted average and principal extraction, the Helix identity, partner uniqueness, the signed class bound and scalar inequalities under their stated hypotheses. Specializing to powers of two, counting residues, the asymptotic interpretation and comparison to the original source are hand arguments. To replay, build AxisDepth and its linked dependencies first on Nucleus and put the resulting modules on LEAN_PATH.
