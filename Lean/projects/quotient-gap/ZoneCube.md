# What survives when the pen records derivatives?

[Lean](ZoneCube.lean) · [Nucleus replay](ZoneCube.log) · [Integer example](cube146.py) · [First moment](ZoneAlias.md)

The first position moment distinguishes the previous two-site controls. Four-site controls can hide it. On the real support of squarefree sites prime to six in (n,√3 n], the alternative signs below destroy arithmetic information. They are not other Möbius functions, valid prime growth histories or a counterexample to the desired estimate.

## Finite test

Use z=exp(π i s) and the physical pen Σ g(a)z^a separately in each [diagonal zone](CutOrder.md). At every q-th root, a four-site change proportional to

    z^a − z^(a+h) − z^(a+k) + z^(a+h+k) = z^a(1−z^h)(1−z^k)

has zero value and first derivative when q divides h and k. Even the entire signed first moment per residue is unchanged. The second moment of the displayed pattern is 2hk. All sites are distinct in the experiment. Each sign flip is part of a disjoint exchange with an opposite sign.

Use top positions in (1.15,1.16] and (1.32,1.33] in units of n. Subtract two distinct multiples of q, each in (0.040,0.065] times n for the low group, (0.040,0.047] times n for the middle group. The other three positions in each group remain inside their own zone. Only top against top earns the strip bonus. With m low and k middle groups, top changes +2 and 2σ, the mixed second difference of W is 8σmk. Indeed for changes f,g the constant part contributes zero and the bonus factors into the two top indicators. Polarization counts both orders.

Exact checks for q=96, including every divisor. Run python -B cube146.py beside omegaLocal.py. Columns are original, low alone, middle alone and both. Each row is a separate experiment, with no repeated endpoint in a control.

    n        σ     m     k      original      low        middle      both        mixed
    100000   +   139    64        15929      29885       27173      112297       71168
    100000   −   139    65        15929      29885        4501      −53823      −72280
    1000000  +  1533   997      −115046     523818      −58670    12807402    12227208
    1000000  −  1533   985      −115046     523818     −162026   −11603202   −12080040

At 10000 the greedy test found no middle group. No finite threshold or optimal packing is claimed.

## Hand extension to every fixed derivative order

Fix a common period q divisible by six and dimension d≥2 independently of n. Any finite rational frequency list admits such a common period. There are controls preserving the first d readings (derivatives 0 through d−1) per zone at all q-th roots, with W of either sign and magnitude of order n². Constants depend on d and q. This does not give a result for growing d or q together.

1. Use two families of additive d-cubes with corners x+Σ εᵢ hᵢ, εᵢ in {0,1}. Choose positive distinct increments with distinct subset sums and small total in scaled units. Place the top corners near 1.15 and 1.5/1.15, then increase the second top slightly so only the top-top product exceeds 1.5, and stays below 2. This works by first choosing increments small enough for the zones, then taking a perturbation smaller than the minimum loss from dropping one increment. All inequalities hold on sufficiently small open intervals around each corner. Require every corner to be 1 mod q. An alternating sign change has pen proportional to z^x Π(1−z^hᵢ), with a zero of order at least d at every sampled root.

2. Prescribe an alternating pattern of actual Möbius signs on one such cube. Its indicator is a product over corners of (μ²+σₑμ)/2, with σₑ the prescribed sign, times the interval and residue restrictions. There are ≫ n^(d+1) squarefree cubes before prescribing signs. To see this, take a small parameter box realizing the open intervals. For primes up to a fixed P including all divisors of q impose x=1 and every increment zero modulo Q=lcm(q,Π p² for p≤P). This leaves a positive fixed fraction. For each larger prime p up to √(2n), fixing the increments, at most a fraction 1/p²+O(Q/n) of allowed x have a specified corner divisible by p², by coprimality. Sum over corners and primes, taking P sufficiently large depending on d and then n large. The relative loss is less than half.

3. All expansion terms containing a bare μ are o(n^(d+1)). Use [Tao and Teräväinen, Theorem 1.4](https://arxiv.org/pdf/2107.02158#page=4) and their [Gowers–Cauchy–Schwarz inequality (4.1)](https://arxiv.org/pdf/2107.02158#page=13). Embed [1,2n] by zero extension into a cyclic group of size greater than 10(d+1)n and comparable to n. The interval norm estimate gives o(1) for the extended μ. Cubes supported there lift uniquely to integer cubes since first differences have representatives of size ≤2n and no subset sum can wrap back. Apply the inequality to the corner functions. At a chosen bare μ corner the fixed residue indicator is a finite sum of linear phases, which preserve the norm for d≥2. The extra interval cutoff costs o(1) in the limit: on the cyclic group approximate the scaled interval to arbitrary fixed mean absolute error by a bounded trigonometric polynomial of fixed degree (Fejér approximation, with group size a fixed multiple of n). Each harmonic preserves the norm. The average error in the cube product is bounded by the single-corner mean error as all other factors are bounded by one. Let n tend to infinity first, then the approximation error to zero. The other μ² factors need no uniformity. Thus the squarefree term from step 2 survives with factor 2^(−2^d).

4. Each site lies in O_d(n^d) cubes since fixing that corner and the increments fixes x. Greedy deletion leaves ≫ n disjoint cubes in each zone. Flip their alternating signs, prescribing the top changes as in the finite example. The exact mixed term is still 8σmk. The two self-terms vanish by constant kernels inside each zone and zero total changes. The original response and linear interactions are o(n²) because every kernel section is a constant plus an interval and the actual Möbius prefix sums prime to six are uniformly o(n), as in [GrowthPen](GrowthPen.md). Hence the two signs give opposite quadratic responses.

Lean checks the four-site algebra, affine-weighted equality, second moment, product inequalities and the separated mixed identity under explicit mass and kernel hypotheses. Python checks the actual sites and sign exchanges. The asymptotic argument is external to Lean. It uses no target bound, principal window, RH or GRH. What remains open is the arithmetic estimate on true μ. More fixed derivatives alone cannot supply it through a bound universal over signed assignments.
