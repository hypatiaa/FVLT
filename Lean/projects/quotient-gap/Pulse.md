# Signed pulses and overlapping bands

[Previous dilation test](SignedLift.md) · [Gram ledger](GramLedger.md) · [Earlier centered inverse](RoughStrip.md) · [Full-sum benchmark](ScaleTone.md)

**Status.** A fixed power is saved in replacing the population at a sublinear pulse threshold. The full sum still needs a saving. The estimates use no principal window, RH, GRH or prior bound on the target.

## Checked on Nucleus

| Module | Replay | Scope |
|---|---|---|
| [Pulse](Pulse.lean) | [14](Pulse.log) | Threshold walk, mass, signed cross and replacement |
| [PulseChain](PulseChain.lean) | [4](PulseChain.log) | Change of threshold and telescoping |
| [PulseJoint](PulseJoint.lean) | [7](PulseJoint.log) | Joint reading, forward and reverse transfer, mass criterion |
| [PulseRate](PulseRate.lean) | [4](PulseRate.log) | Count criterion and its band consequence |
| [PulseStrip](PulseStrip.lean) | [4](PulseStrip.log) | Band to prefix and conditional zeta strip |
| [PulseOverlap](PulseOverlap.lean) | [4](PulseOverlap.log) | Overlap geometry and conditional comparison of two means |

Use f(x) = μ(x) on integers coprime to 6 and zero elsewhere. Within n < x,y ≤ √3 n use K = 1 + 1{3n² < 2xy ≤ 4n²}. Write Q(g,v) = gᵀKv and W₀ = Q(f,f) = H(n,1,1). Ordered pairs include the diagonal.

Start with zero just after n. Add each f(x) in order. At absolute height at least h > 0, emit the entire signed height at x and reset. Write A for the emissions and E = f − A. Each input belongs to one run at this threshold. There is no endpoint matching. A pulse aggregates a run, with no extra copies of the original sites.

Every interval sum of E is a difference of two residual heights, hence at most 2h in modulus. A row sees the whole band and one reciprocal interval. Thus |Q(g,E)| ≤ 4h ‖g‖₁. Using ‖A‖₁ ≤ ‖f‖₁ ≤ n gives

    W₀ − Q(A,A) = 2Q(A,E) + Q(E,E) = Q(f,E) + Q(A,E)
    |W₀ − Q(A,A)| ≤ 8h ‖f‖₁ ≤ 8hn.

This gain comes from bounded interval discrepancy. It does not require a favorable cross-term sign. At h = √n it bounds the error by 8n^(3/2). For integer h each nonzero pulse has size h by unit increments. At most n/h are emitted. With p pulses, signs ε and positions t, put

    J = (Σ ε)² + Σ εᵢ εⱼ 1{3n² < 2tᵢtⱼ ≤ 4n²}.

Then Q(A,A) = h² J. The general Lean formula uses A/h directly. Pulse.target and Pulse.back show that J = O(n/h) and W₀ = O(hn) imply each other at that scale. This accurately locates the signed term but supplies no independent estimate.

## Costs across scales

Write b(h) = h ‖A_h‖₁, equal to h² p(h) for positive integer h. The change in the quadratic reading from h to 2h costs at most 12b(h)+6b(2h). The chain telescopes differences of readings, never grants separate matching capacity at each level. If b(h) ≤ Cn at all dyadic thresholds, summation until h > n gives O(n log n). This conditional argument loses a logarithm. It does not prove that such loss is necessary.

At one threshold h ≥ 1 with h³ ≥ n, the hypothesis p(h)h² ≤ Cn gives |W₀| ≤ (8+8C²)hn. Taking h = ceil(n^(1/3)) would yield O(n^(4/3)). This hypothesis is strong. Since ‖A‖₁ ≤ (h+1)p(h), it also gives ‖A‖₁+h = O(n^(2/3)) at that choice. Pulse.pulseStrip proves that a bound ‖A‖₁+h ≤ C n^r + 1 at some positive threshold for each n, 0 < r < 1, implies ζ(s) ≠ 0 for Re s > r. The proof approximates any cutoff m within two sites by floor(√3 n) with n ≤ 2m/3 and iterates. No zero-free strip is asserted unconditionally.

## Finite experiment

[Exact script](pulse200.py) · [values](pulse200.csv) · [dyadic script](pulse_chain200.py) · [chain](pulse_chain200.csv) · [controls](pulse_controls200.py) · [control values](pulse_controls200.csv). Run each with Python 3. The first checks all four terms against direct summation on 1,000 small cases. The controls use one seeded shuffle preserving support and sign totals, and an all-positive comparison on the same support. The independent sparse calculation uses integer cutoffs.

At n = 1,000,000, h = 31, 222,518 occupied sites give 240 pulses. J = 4 − 132 = −128. The terms are −123,008 + 8,432 − 470 = −115,046. The shuffle gives 250 pulses and −112,610, the positive control 7,178 pulses and 71,563,062,750. At h = 1000 the real walk emits nothing, so the residual carries the full value. These are exact examples, with no asymptotic or uniqueness inference.

## Two regional means, hand analysis and formal boundary

A separate approach centers the truncated inverse. For U = floor(n^(1/4)), z = 1{coprime to 6}, u = f restricted through U, let A = −u * u * z (Dirichlet convolution), E = f − A, S = Σ u(d)/d. On the band E agrees with the Type II term of [TypeTwo](TypeTwo.md). The centered signal is E_c = E − S²z. Over any interval the sum of A+S²z is O(U²) by counting the two admissible residue classes for each product d₁d₂. Both f and E_c have mass O(n(1+log n)²) by summing n/(d₁d₂) and the endpoint errors. Applying the same two-interval row argument gives W₀ = Q(E_c,E_c) + O(n^(3/2)(1+log n)²). This hand variant of [RoughStrip](RoughStrip.md) retains the cancellation of the constant terms with coefficients +1, −2, +1. The centering alone does not bound Q(E_c,E_c).

Split at √2 n. For constant regional values a,b the continuum form on [1,√3] has matrix with entries L₁²+H₁₁, L₁L₂+H₁₂, L₂² where L₁ = √2−1, L₂ = √3−√2. Integrating the clipped reciprocal intervals gives H₁₁ = 1/2 − (3/2)log(4/3) and H₁₂ = 3/2 − √3 + log(3/2)/4 + 3log(4/3)/4. Its determinant is about −0.02272. An individual band permits nonzero null directions.

**Uniformity changes the test.** For n ≥ 100 let m = floor(11n/10). The intervals [1.25n,1.30n] and [1.44n,1.50n] straddle the split as two separate probes. Both are in the lower part of the m band. If their common readings l,r are within t of a,b respectively and both within t of the next lower mean c, then |a−b| ≤ 4t. Normalize the three nonnegative quadratic coefficients to sum to one. If the normalized form is at most t², both |a| and |b| are at most 6t. PulseOverlap checks this algebra and the exact integer geometry, not the analytic probe hypotheses.

Here is why strong low-frequency control would provide the probes, as a hand argument. Use two fixed nonnegative smooth bumps of x/n supported strictly inside those intervals and normalize their f readings by the corresponding z readings, each comparable to n. For either scale s = n,m the discrepancy between E_c and f on these weighted sums is O(s^(1/2)) by partial summation. Let v be E_c minus its two regional means times z on that scale. Suppose for fixed 0 < δ < δ₀ < 1/2 the integral of |Σ v(x)x^(−it)|²/(1+|t|) on |t| ≤ s^δ₀ is O(s^(2−2δ)). Fourier inversion in log(x/n) and Cauchy–Schwarz give O(s^(1−δ)) on each bump, since its transform has finite squared integral weighted by 1+|t|. The tail is smaller by rapid decay and the mass bound. Thus the common probes have error O(n^(−δ)). A simultaneous coarse form bound O(n^(−δ)) permits t = O(n^(−δ/2)) in the comparison. The band total of f would then be O(n^(1−δ/2)), giving a prefix saving by Pulse.fromBand and a zero-free half-plane by [GramStrip](GramStrip.lean). This explains why a single-band null direction cannot by itself demonstrate a weaker uniform hypothesis.

The next useful estimate should retain the signed residual pairing instead of imposing small absolute low-frequency energy on both neighboring bands. The [previous hand benchmark](ScaleTone.md) remains unchanged. No claim of a fixed power saving for W₀ or of square-root cancellation.
