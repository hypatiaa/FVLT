# From the Vernier x-axis theorem to the depth instrument

[Lean](AxisDepth.lean) · [Phase audit](axis_check.py) · [Results](axis.csv) · [Depth decomposition](DepthVernier.md)

**Exact result.** At zero phase the combined instrument reads 4W. Its magnitude estimate is equivalent to the original one after this normalization. Independent uniform cancellation remains open.

## Two distinct centers

[FourierHelix.full_comb](../factorial-oracle/FourierHelix.lean#L120) removes the carrier and leaves a real kernel. With zero carrier, unit radius, N=1 and three centered teeth, the walk at lag h is 1+2cos(πhs). Here the center is **one**. Define A(h,s) by subtracting one and dividing by two. It is real, invariant under h ↦ −h and equals one for every h at s=0. In particular A(0,s)=1. Removing the center of this walk does not remove interactions at equal depth.

[The three-tooth arithmetic theorem](../farey-character-bridge/ThreeToothVernierBridge.lean#L437) instead sums over reduced numerators. At any odd q>1 its center sums to **zero**. Each flank gives μ(q). Thus the row endpoint E(q)=2μ(q). The character-weighted sum over (x/2,x] restricted to units modulo six recovers twice the twisted band for x≥2. That dyadic band differs from the sites of W. Taking the row readings before summation retains the exact mask.

## The join

Let V be the squarefree units modulo six in (n,√3 n], n≥1. Let d(a) be the unique retirement depth of a and K(a,b)=1+[3n²<2ab≤4n²]. For every real s,

    M(s) = Σ_{a,b∈V} E(a) E(b) K(a,b) A(d(a)−d(b),s)
         = 4 Σ_{a,b∈V} μ(a) μ(b) K(a,b) cos(π(d(a)−d(b))s)
         = 4 F(s).

Lean proves the first equality for arbitrary finite odd sites above one, weights and real labels. It specializes the zero reading to the exact product strip and proves the norm equivalence. The grouping into F uses the prior disjoint partition. Each ordered product occurs once. The two flanks are readings of one site, never two matching allowances. No principal-window estimate, RH or GRH is used.

## A third-turn measurement

For F(s)=Σ Cₕ cos(πhs) over nonnegative integer lags, Lean checks

    F(0)+2F(2/3) = 3 Σ_{3 divides h} Cₕ.

This cancels the lag classes 1 and 2 modulo three in the combined reading. It preserves C₀, including distinct sites retiring at the same depth. Averaging the six samples s=j/3 for 0≤j<6 selects multiples of six by finite geometric summation. The script checks the latter by integer arithmetic on the 18 previously computed partitions. Those samples are alternative probes of the same products. No extra endpoint credit follows.

At n=900 with the last-tail rule, F(0)=254, F(2/3)=398, and the third-turn average is 350, namely 398−48. The six-sample average is 398. With the majority rule the corresponding numbers are 254, 59, 124 and 116. Neither the size of a filtered reading nor its sign relative to W is forced by reflection.

The remaining obligation is to control the same-depth and nearby signed terms together at s=0. The [remote-lag bound](DepthVernier.md) still applies. The alternate-sign example there defeats a geometry-only inference, without giving a counterexample for actual Möbius weights.

## Reproduction

Use Lean 4.35 with the Mathlib environment in the replay. Build CrystalBridge.lean, ThreeToothVernierBridge.lean and FourierHelix.lean from the two linked directories with their oleans on LEAN_PATH before checking AxisDepth.lean. The replay records all four source hashes. The dependencies used here are finite identities. Run python axis_check.py alongside depth.csv for the phase checks. The script uses the previously verified lag totals and does not recompute the Möbius sieve.
