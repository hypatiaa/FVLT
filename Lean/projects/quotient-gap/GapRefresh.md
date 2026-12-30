# What inherited gaps can pay across refreshes

[Previous sweep](FirstContact.md) · [Lean](GapRefresh.lean) · [Nucleus replay](GapRefresh.log) · [Cases](gap.csv) · [Reproduction](gap_check.py)

**Verdict.** A linear budget survives across all refreshes at each fixed doubled width. Summing those budgets gives O(n log n). On selected subsets of actual Möbius sites there is no universal O(n) bound on total span, on the signed form change, or on the terminal magnitude under the one-anchor refresh rule. The counterexamples are specially chosen starting populations. They do not settle the full band or the remainder produced by RatioCycle. No original cancellation estimate, principal window, RH or GRH is used.

## One scale through all refreshes

Let V be the squarefree integers coprime to six in (n,√3 n]. On a starting subset S use f=μ and the full ordered form W with kernel 1+[3n² < 2ab ≤ 4n²]. Freeze nearest-neighbor distances on the active set at the start of each sweep. For h=1,2,4,... process anchors with h<d≤2h in increasing site order. Pair with the nearest available opposite within 2h, breaking ties to the left. Remove both permanently. Refresh the distances after the sweep and stop when stalled. Call the terminal vector g.

For two used anchors at the same h, the later one was still present when the earlier distance was computed. Their separation exceeds h, even across sweeps. Thus m_h such anchors satisfy (m_h−1)h ≤ n. Their total span is ≤2hm_h ≤4n. If q distinct scales are used, total span is ≤4nq and |W(f)−W(g)| ≤32nq by the prefix sampling argument of FirstContact. Here q ≤ 1+floor(log₂ n). No factor counting refreshes is required.

The exact total span is also the sum over consecutive original gaps of length times the number of matched arcs crossing the gap. A new gap inherits all interior lengths. Nothing in site disjointness makes the multiplicities one.

## A signed counterexample for selected subsets (hand proof)

Normalize positions by n. Begin with the two signs (+1,−1). Repeat k times the substitution

    s ↦ (s,s,−s,+1,−1).

Place the resulting 2·5^k signs at equally spaced points starting at 1.04 with step d=1/(200·5^k). They lie below 1.05. In one sweep each group keeps its first sign and deletes its second with third, then fourth with fifth. Indeed the previous group has already consumed its last site. The first sign sees only its identical next sign. Each subsequent available initiator has a unique eligible neighbor. This requires the doubled radius to reach adjacent sites but exclude second neighbors, with one common scale in the group. After refreshing, the word has shrunk one level with spacing multiplied by five. The last two opposite roots cancel as well.

For any fixed k take n=600·5^k·2^t with t tending to infinity. All spacings in integer units are 3·5^j·2^t, strictly between consecutive powers of two. There is therefore a positive perturbation tolerance in normalized units depending on k for which the same comparisons hold at every level. The two distant groups added below have no influence on these choices.

At level j, starting at zero, there are 2·5^(k−1−j) parent groups. Each has two arcs of length 5^j d. Their orientations are s and +1. The sum of parent signs is zero. Hence the unsigned length per level is 1/250 and the signed length is 1/500. The final root pair adds 1/200 to both. For the ideal signed prefix R, integrated over [1.04,1.05],

    ∫ R = (2k+5)/1000,      |R| ≤ k+1.

The height bound holds because within each level all arcs have disjoint interiors. The set where R ≥ (k+1)/10 has length at least 1/1000 by integrating the bounds on it and its complement. Remove tiny neighborhoods of the finitely many endpoints, retaining at least 1/2000 and reducing the perturbation tolerance as needed. All those readings survive the perturbations. We may also ensure total length at least (3k+4)/1000.

### Realizing the signs and reading the hidden prefixes

For each ideal site choose an actual eligible integer with the requested Möbius sign in its perturbation interval. The elementary two-sign argument in [TwinRise](TwinRise.md) guarantees this for sufficiently large t at every fixed k. Its density constants for these tiny intervals may depend on k. Only one site per interval is needed.

Map retained cut positions x to probe positions a=1.5/x. The resulting finite union has length bounded below independently of k since the absolute derivative exceeds one there. There are ≥ c n eligible sites in it for an absolute c>0 and sufficiently large t depending on k. Indeed on each interval counting integers coprime to six gives length times n/3 plus O(1), and excluding prime squares above three costs at most length times n/4 plus O(√n). The finite number of components is fixed before t grows. At least half the eligible sites have one common sign σ. Choose m of these and m sites of opposite sign in (1.24,1.25), using TwinRise on this fixed second interval. We can take m ≥ c' n with c'>0 independent of k. Leave all other sites out of S.

Both added groups have at least two sites and are each much narrower than half their distance to other groups. Neither can initiate a cross-group match. The word cannot reach them either. Every word-word and word-to-(1.24,1.25) kernel value is one. Those contributions vanish by balance. Each probe sees the word with weight one through its cut and two thereafter, giving −R(x) before multiplication by σ. Including both orientations,

    |W(f)−W(g)| = 2 |Σ_probes σ R(1.5/a)| ≥ m(k+1)/5.

Taking k arbitrarily large disproves any constant times n estimate uniform over these starting subsets. No specific divergence rate in n is inferred. For the terminal form, probe-probe weights are one, the second group's internal weights are two and mixed weights are two. Thus

    Σ g = 0,      W(g) = m² + 2m² − 4m² = −m².

Even vanishing total mass is insufficient on this class. The initial form is itself large. These examples provide no contradiction to the conjecture for the unfiltered population, nor are they shown to arise from earlier prescribed sweeps.

## Reproduction and scope

Run python -B gap_check.py beside contact_check.py and grid_check.py. The full and ratio cases use the previous input definitions including the width-2048 ratio construction. The selected checks use actual trial-divided signs, spacing 3072, m=floor(n/100000), positive probes and the opposite group. They check their own comparisons directly. They illustrate the construction, with no assertion that four finite depths prove the asymptotic claim.

|Start|n|Sweeps|Scales|Peak gap multiplicity|Total span|W(f)|W(g)|
|---|---:|---:|---:|---:|---:|---:|---:|
|Full|1000000|12|7|4|257274|−115046|−115902|
|Ratio|1000000|7|7|4|15624|−128391|−128157|
|Selected k=4|384000000|5|5|5|8064226|−14757064|−14745600|

FVLT MultiscaleSignedEnergy on the 1250 signs of the depth-four word gave sum zero and diagonal 1250. That series check omits the probe sites and does not evaluate the sharp product kernel. The exact script recomputes the kernel on the entire selected set.

Lean verifies the finite inequalities, substitution sums, signed-area recurrence, measure implication, perturbation comparison and probe and terminal algebra. The packing interpretation, full word construction, choice of arithmetic sites and asymptotic conclusions are hand arguments. The next missing input is a restriction on sign patterns and their reciprocal readings specific to the full population and the actual inherited survivor sets.
