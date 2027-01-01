# What the white ring tells us

[Play the clock](https://hypatiaa.github.io/FVLT/guide.html#rosette) · [Arithmetic Atlas](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/index.html#path?walk=White+ring+and+shuffle&node=ringRingBound_ratio_thirty) · [Nucleus replay](RosAudit.log)

At cutoff 12 pause at tick 36. The white ring lies exactly $1/18$ below the gold point. Move the **start** of the 36-tick sum by two ticks. The two squared distances, measured before dividing by 36, always add to 16.

![The arithmetic path and the shuffled comparison](WhiteRing/comparison.svg)

The half-cycle mean square is **8** over cyclic starts and **7776/71** over permutations. The finite permutation comparison has the covariance shape of a Brownian bridge. Gaussian increments and a Brownian limit are separate questions.

## What Lean checks

* [RosZero](RosZero.lean) takes the existing [clock](ClockFourth.lean) through its exact average, the change across cutoffs, and Dirichlet inversion. [RosEta](RosEta.lean) gives the logarithmic prime phase and proves the paired sum is zero exactly at zeta zeros in the open strip. The summability and continuation are proved separately. See [derivation and animation](RosetteToZeros.md).
* [RosIntegral](RosIntegral.lean) proves the reciprocal integral unconditionally for real part greater than one. The extension and RH implication require CenterGrowth, an explicit, **open** estimate at every positive epsilon. The proof adapts the [existing Mertens criterion](https://github.com/hypatiaa/FVLT/blob/a44f7e11e57bb66fe8fa151952627deb72f36047/Lean/projects/arithmetic-fourier-rh/Verified.lean#L9933-L10038).
* [ShuffleRing](ShuffleRing.lean) averages over every permutation of labeled points. [RingWave](RingWave.lean) adapts ClockFourth orthogonality to complex amplitudes. [WheelGap](WheelGap.lean) bounds the rational frequencies and the product of the wheels.
* [RingBound](RingBound.lean) proves the sine formula for cyclic starts, a bound of $X^2 E/4$ for every window length at $X\ge9$, and a half-cycle ratio below $30/X$ for $X\ge25$ and positive moving energy. More generally any nonempty included prime set $P$ gives the bound $X^2\prod_{p\in P}p/X^{|P|}$. The window starts at offset zero in the general formula. Averaging over the complete period permits any choice of first tick.
* [HalfRing](HalfRing.lean) checks the actual six moving coefficients, the four residual steps, the halfway position, the two-start identity and the cyclic mean square. [RingTotals](RingTotals.lean) checks the all-permutation value at 12, the averages over lengths and the squared-distance scaling. [Detailed comparison](WhiteRing/WhiteRing.md).

The centered measurements stay unchanged under translation. They measure how closely the running mean tracks its center. They give no independent bound on the size of that center. No physical endpoints are allocated by an average over overlapping windows.

## Reproduce

Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. In a clean copy with the built Mathlib packages on LEAN_PATH and the matching toolchain on PATH, run bash replay-ring.sh. [Replay script](replay-ring.sh) · [Axiom audit for 102 declarations](RosAudit.lean). The first log line records the Mathlib revision. The checkout uses LF for replay hashes.

For the separate floating-point checks, use Node with a trusted [Pages checkout](https://github.com/hypatiaa/FVLT/tree/df466b7a1554779a7147401945869e5ced151c0e). Both scripts execute selected JavaScript from that checkout.

~~~sh
node replay600.cjs PATH_TO_PINNED_PAGES
node WhiteRing/white.cjs PATH_TO_PINNED_PAGES/guide.html
~~~

[Arrow replay](replay600.cjs) · [MertensPen input](moves100.json) · [Output](viewer-output.txt) · [White-ring replay](WhiteRing/white.cjs) · [14,688 ticks](WhiteRing/ticks.csv) · [Summary](WhiteRing/summary.json)

The implementation of the numerical tail, its rounding and the browser drawings remain outside the Lean proof.
