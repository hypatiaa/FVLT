# From adaptive hits to fixed sliding windows

[Previous singleton study](SingletonGap.md) · [Lean](HitGrid.lean) · [Nucleus replay](HitGrid.log) · [Python](grid207.py) · [Results](grid207.csv)

**Conditional transfer, no new unconditional hit exponent.** The signed sum on four distinct sites gives a sufficient test on deterministic windows. No randomness or independence of Möbius signs is used. The missing estimate is strong. A control below shows why it must not be inferred just from the hit bound.

## Accounting with no loss in the number of scales

Use the original ordered f in {−1,0,1}, Möbius on integers coprime to six and zero elsewhere, on (n,floor(√3 n)]. Reset at absolute height h=ceil(cuberoot n). Do not delete the singleton pairs or alter the stopping times. Write H=h². Long completed runs of length at least H contribute at most n in hit energy. For h=1 there is nothing else to prove.

Let J be the largest power of two strictly below H. Use lengths L=J/2^k down to 1, and t_k=(h/20)(9/10)^k. Write S(I) for the sum on a window. Let N_k count every integer start of a length L window contained in the band with |S(I)|>t_k. Then

    p_short ≤ Σ_k N_k/L.

Proof. For one common shift a modulo J use all aligned cells (a+jL,a+(j+1)L] at every scale. Partition each short run into maximal contained cells. Singletons ensure coverage. At most two cells occur at a given length, since a maximal cell has a parent crossing one of the two run boundaries. At the largest length even two cells cannot fit because 2J≥H. The finite sum of twice the thresholds is strictly below h. Hence at least one cell exceeds its threshold. Charge one such cell per run. Chosen cells are spatially disjoint, even at different scales. Use the count of all eligible cells only as an upper bound. Averaging this inequality over the J shifts gives exactly N_k/L because each window is aligned J/L times. Shifts are alternative proofs, never additive endpoint capacity. No zero padding, unfinished tail charge or extrapolation outside the band is required.

For any nonnegative integer thresholds with twice their sum below h the same proof works. The script minimizes the sum of sliding counts divided by lengths by dynamic programming over that finite budget. It sees every window, so this is a post hoc upper bound.

## Sufficient arithmetic input

Let M₄(L) be the sum of S(I)^4 over all contained windows of length L. If M₄(L) ≤ C n L² uniformly at the listed lengths then

    (N_k/L) H ≤ 160000 C n (5000/6561)^k,
    p H ≤ (1 + 673000 C)n.

Indeed N_k t_k⁴ ≤ M₄(L), L ≤ H/2^k, and the resulting geometric series converges. There is no logarithmic factor. The thresholds alone could also be attacked without bounding a full fourth moment. Compare the general moment-to-maximum strategy of [Móricz](https://acta.bibl.u-szeged.hu/14646/1/math_039_fasc_003_004_353-366.pdf). No probabilistic maximal inequality is invoked here.

For one window let D=Σ f² and Q be the sum of products over ordered quadruples of pairwise distinct sites. Expanding by multiplicity, or adding one site at a time, gives

    Q = S⁴ − (6D−8)S² + 3D² − 6D.
    S⁴ ≤ 2Q + 30D² + 12D,       Q ≤ 2S⁴ + 3D² + 16.

For the recurrence, adding x contributes four choices of its position times x times the old ordered distinct triple sum S³−(3D−2)S. This follows by removing equal-index terms from the cube using f³=f. Since D≤L and there are at most n windows, a one-sided bound Σ_I Q(I) ≤ C′ n L² suffices and is equivalent up to constants to the fourth moment input. It is open. Equal-site terms have been absorbed by inequalities, without estimating the signed interaction by its absolute value.

## Why the input is stronger on general walks

On a band of length comparable to n, take h² consecutive +1 steps and zeros elsewhere. There are h hits and h³=O(n) energy. At a dyadic length comparable to h²/2, order h² windows have sums comparable to h². Thus M₄/(nL²) grows at least as a constant times h⁶/n. This example is not Möbius arithmetic. It refutes a converse based solely on the reset accounting.

## Reproduction and scope

Run python grid207.py with NumPy, redirecting stdout to grid207.csv. The script uses exact integers and rational upper bounds. It checks the ordered-distinct expression by enumerating four-site subsets for n=1000 at lengths up to 16. The signed permutation keeps support and sign counts, while the clustered control assigns +1 to the first H occupied sites then alternates on the rest. It retains support alone. Each control recomputes its own hits. Q_den is the normalization nL² for both moments.

At n=8,000,000 there were 32 completed hits, two short. The optimized tail bound was 366187605/32768, still over 11,000. The maximum M₄/(nL²) over the listed widths was approximately 0.22252 on the actual walk, 0.23055 on the permutation and 120720.53 on the cluster. These finite comparisons do not establish a uniform constant or an arithmetic advantage. An overflow guard stopped the first clustered run. The published version sums safe chunks into arbitrary-precision integers.

Lean on Nucleus checked eleven statements covering thresholds, the witness inequality, injective charging given an injection, averaging, moment and geometric algebra and the signed recurrence. Construction of the maximal cells, incidence multiplicities, triple expansion, arithmetic interpretation and counterexample are hand arguments. No bound on W₀, W(g), RH or GRH follows here. The next test is to keep the signs of the ordered triple prefix and its new site together, or estimate just the costly tail windows with overlap removed.
