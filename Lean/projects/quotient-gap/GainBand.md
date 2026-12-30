# A growing conductor band on a balanced clock

**Result (hand proof).** On a newly constructed common clock, the absolute sum of signed contributions at all conductors 3,6,…,3H is at most 2(3H)² for each of the full and refreshed populations. Choose H the largest power of two at most √n. This gives a uniform 18n allowance for that entire band. A separate choice H ≤ n^(1/3) gives a linear bound for the optimized gain cost within its band.

**Scope.** Tick positions depend on both populations. The exact W values and every strip decision are unchanged. Individual conductor contributions need not be invariant. This does not prove a bound for those conductors on the earlier fixed clock or for W. No original form estimate, principal-window input, RH or GRH is used.

## Why choose shifts

The [previous gain test](SuccessiveClock.md) would require control of a whole family of weighted tests. Restricting the gains to a smooth subclass alone would lower the supremum. In the candidate [GLn Bézout argument](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/Bezout.lean#L15-L30) disjoint support and a separate rank estimate control the joint cost. Here we use disjoint rank intervals and a finite translation average to prove an actual quadratic budget on a subspace. No curve or height theorem is imported.

## Keep the arithmetic fixed

Use the [six-sector construction](OrientedClock.md) for all squarefree sites a coprime to six in (n,√3 n]. Keep the original labels. Let f be their Möbius signs, g the remainder after any fixed disjoint opposite-pair deletions, and D₀,D₁ their occupancies. The experiment uses the prescribed refresh policy. The empty band is trivial. For each population X we keep

    W = M² + Σ X(a)X(b) Hmask(J(a)+J(b)),   M = Σ X(a).

The mask has radius N/6 with half weight at the two boundaries. Neither boundary is hit. Choose d=3H. Sort the lower-half representatives of the reflected fractional parts of z(a)=log(a/(3^(1/4)n))/(log(4/3)/2). There is one distinct rank per site. An integer difference of z coordinates forces (a/b)²=(4/3)^k, impossible at prime 2 unless k=0. An integer sum forces (ab/n²)²=3(4/3)^k. The valuation at 2 forces v₂(n)=−k/2, so k is even, while the valuation at 3 forces k odd. This includes a=b, excluding fixed half-ranks.

Use L=ceil(D₀/H) consecutive blocks of at most H ranks. Take q the smallest power of two at least 8HL and N=6q. Thus d divides N, N=O(n) for H≤√n, and D₀+D₁≤N. For block b starting at zero, offset i starting at zero, assign the lower tick

    4Hb + 1 + i + t,    t in {0,…,d−1}.

The largest tick is at most 4H(b+1)−1. Reflect upper ticks by subtracting the corresponding lower tick from q. Add q times the original floor of z. Every shift preserves strict rank order and reflection. Comparing z(a) with ±1−z(b) proves that every row cut stays the same. No second population is manufactured by reflection.

## One potential for both signals

Fold signed weights into d residues. For each population center the histogram by subtracting its own average over the d residues. Concatenate the two centered vectors. Within one block each site visits every residue once as t varies, since its address is constant plus t or constant minus t. The concatenated block increment has coordinatewise mean zero.

For a fixed shift, within each direction the integer floor can vary. This needs checking for injectivity. Shifts by q times different floors need not vanish modulo 3H, but they vanish modulo H. Two different offsets i in the same direction differ modulo H, hence also modulo d. At most two sites reach any residue, one per direction. The sum of squares of their combined weights is at most twice the sum of their squared weights. Centering can only decrease this cost.

Choose one t for the block making the dot product with the preceding concatenated vector nonpositive, possible by the zero average. This is one joint inequality. The two separate cross terms can have opposite signs. Add the block and repeat. Disjoint blocks give the final bound

    ||Y₀−M₀/d||² + ||Y₁−M₁/d||² ≤ 2(D₀+D₁).

Here Y is the unnormalized residue histogram. Every occupied site contributes once per experiment. The algorithm minimizes the sum of the raw dot products because the centering correction is independent of t. This is a fixed construction after both populations are specified.

## Pay all layers together

For either population, nonconstant Fourier lines with period dividing d have energy E=(d/N)||Y−M/d||² by orthogonality of the d-point transform. Hence E≤2d. This bound is applied once to the union of the lines. For k=(N/d)j with 1≤j<d the absolute mask multiplier is at most |cot(πj/d)|≤d, using sin(π/d)≥2/d. The signed square has real part bounded in absolute value by the squared modulus. Therefore

    Σ_{c=3,6,…,d} |C_c| ≤ d E ≤ 2d².

For any partition into disjoint conductor groups wholly in this band, excluding the constant, |a_i|≤d e_i. Thus Σ a_i²/e_i ≤ d² E ≤ 2d³, omitting zero energies. At H≤n^(1/3) this is at most 54n. A group straddling the boundary must be split or left outside. The two scale choices can produce different clocks.

The remaining terms are 4M²/3 and the contributions with larger active period. Small period and low Fourier frequency are different. In particular k=1 has period N and is untouched. The argument works even for arbitrary signs, so it cannot by itself supply the missing arithmetic cancellation.

## Actual example

At n=900 and H=16 the new clock has N=12288 and cutoff d=48. Both W values remain 254. The refreshed contributions in order 3,6,12,24,48 are

    61/24576, 23/8192, −9/4096, 9/2048, −161/1024.

Their sum is −115/768. Their absolute sum is 1039/6144. The remaining signed expression is 195187/768. The FVLT RamanujanSpectrum instrument independently gave folded nonconstant energies 1655/48 and 1847/48 before multiplication by 48/12288. The result confirms how much of the target remains outside this band.

[Exact table](gainband.csv) · [Python with NumPy](gainband_check.py) · [Lean](GainBand.lean) · [Nucleus replay](GainBand.log)

The script checks every row boundary with exact fractions and evaluates the band with integer window counts. The cost column treats each conductor separately. The remaining column subtracts the band from the direct W. Lean covers spacing, collision, centering, the zero-mean selection and energy recurrence, the conditional scale and gain inequalities and transfer. The clock embedding, counting, Parseval identification and asymptotic argument are hand proofs.
