# What four crossing windows can hide

On the full squarefree support a change of signs can preserve every initial residue total modulo six and still give a refreshed absolute reading of order at least n log² n. The construction changes the Möbius law. It tests the sufficiency of coarse estimates. The genuine uniform question remains open.

## Genuine signs near a moving boundary

Use V = {n < v ≤ √3 n, squarefree, coprime to 6}, f(v) = μ(v), K(x,y) = 1 + [3n² < 2xy ≤ 4n²] and W(u) = Σ u(x)u(y)K(x,y) over ordered sites in V. Set h = min(⌊n/50⌋,⌊√n⌋ bit_length(n)), so h is asymptotic to √n log₂ n. Take real X between 1.10n and 1.15n, Y = 3n²/(2X). Around each center t use (t−4h,t−3h] and (t+h,t+2h], called A−, A+ at X and B−, B+ at Y.

For sufficiently large n these boxes are disjoint inside the band. K is 1 on A by A and 2 on B by B. Only A+ by B+ gets the extra unit across the two groups, since 2X < 3Y and 2Y < 3X and the upper cutoff stays clear. For signed sums a,b,c,d in that order the one-way cross contribution is (a+b)(c+d)+bd.

For all X outside a set of measure O(n/log⁶ n) each of these genuine readings is O(h/log⁶ n), giving a one-way cost O(h²/log¹² n) = o(n). Apply [Matomäki and coauthors, Theorem 3.1(i)](https://arxiv.org/pdf/2411.05770#page=26) with base n, T=0, H=40h, A=6 and a small fixed epsilon, using the [progression supremum](https://arxiv.org/pdf/2411.05770#page=3) for residues 1 and 5. Use starts t−20h for t in {X,Y,2n²/X,2n²/Y}. All starts are in [n,2n] eventually. Each map has absolute derivative bounded above and away from zero, so pulling back the four exceptional sets preserves their order of measure.

For r(x)=Σ f(v)K(x,v), moving x by at most 4h from X or Y changes r by O(h/log⁶ n) at such good centers. Indeed each of the two moving boundaries travels at most 8h by differentiation, and clipping to the support interval leaves at most two short interval sums. The constant part cancels exactly.

## Four alternative sign assignments

In each window the squarefree count in residue 1 modulo six is
h/6 times ∏ over primes p>3 of (1−1/p²), plus O(√n), by expanding μ² as a sum over square divisors and counting the resulting progressions. The leading constant is 3/(2π²). The genuine signed estimate above therefore leaves at least m = ⌊h/24⌋ of each sign there for large n.

For σ,τ independently ±1, flip m sites of original sign σ in A− and m of sign −σ in A+. Do the same with τ in B. Use the same choices within each group whenever its orientation repeats. Each trial changes 4m distinct sites, all in residue 1. Both group totals survive. Denote the changes by uσ and vτ. Their window sums are −2mσ, 2mσ, −2mτ, 2mτ.

The self terms vanish by the two constant kernels and balance. Thus

    W(f+uσ+vτ) = W(f) + 2⟨uσ,r⟩ + 2⟨vτ,r⟩ + 8m²στ.

At good centers the two linear terms are O(h²/log⁶ n) = o(n) by subtracting r at the respective centers. Even without this estimate the contrast (++ minus +− minus −+ plus −−) is exactly 32m². At least one absolute reading reaches 8m².

Run [the gap refresh](GapRefresh.md) separately in each trial. At width w, used anchors stay more than w apart even across sweeps, since a later anchor was present when an earlier gap was measured. Each length is at most 2w, so total length per width is at most 4n. Removing one opposite pair of length d changes W by at most 8d by differencing the two rows against the populations before and after removal. Each reciprocal floor moves by at most twice d. This uses only unit magnitudes. The maximum refreshed absolute reading is therefore at least 8m²−32n bit_length(n), which grows faster than n. Endpoints are removed once per trial. No capacities are combined across trials.

## Why this matters for conductors

Every unnormalized unit-phase sum changes by at most 8m. On O(n^a) frequencies with any fixed a<1 the perturbation energy is O(n^(1+a) log² n), smaller than n²/log^B n for every fixed B. Thus whenever the original population meets that family of [energy estimates](DensityBand.md), so do the controls by the squared triangle inequality. Even the almost-everywhere interval bound at H=40h survives with an enlarged exceptional set, since only O(h) additional starts see a changed site. No Fourier estimate for the refreshed controls is assumed.

The missing input is specific to genuine signs. A typical local saving cannot simply be summed over n/h windows. The next test is a signed estimate across the reciprocal boundaries including exceptional windows. No original bound, principal window, RH or GRH enters this argument.

## Verification scope

[Lean](CrossProbe.lean) and the [Nucleus replay](CrossProbe.log) cover the tile identity, balance, local inequality, contrast, peak and conditional transfer. The arithmetic construction and asymptotics above are hand arguments. [The script](probe87_check.py) uses integer products and prefix sums at X=9n/8 and checks endpoint disjointness separately after each refresh. [The table](probe87.csv) uses the finite cap h=⌊n/50⌋ throughout. G denotes a refreshed value, p and m in suffixes denote plus and minus. The fixed centers carry no typicality claim.
