# A disjoint matching construction for the signed strip

**Partial result.** There is a distribution on genuine disjoint matchings in which every score is within 12 of the uniform matching mean. The vector of expected nonconstant conductor readings differs from its uniform counterpart by at most 4 in total absolute error, in matching units. The construction uses the mean. It supplies no independent bound on that mean.

The [two-list calculation](FoldLedger.md) preserves conductor sums exactly with multiplicities. Here we go back to the individual sites. The [candidate argument on independent conditions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/IndependentConditions.lean#L134-L146) motivates charging disjoint contributions against one budget. We pay for at most two changed partners in each outcome. No code theorem, original cancellation estimate, principal window, RH or GRH is assumed.

## Normalization and the open question

Take the active squarefree sites coprime to six in (n,√3 n] with their actual signs. Adjoin one zero-weight dummy when needed for even size D. The empty case is trivial. Use the complete graph with integer edge score

    w(a,b) = g(a)g(b)(1 + [3n² < 2ab ≤ 4n²]).

A matching score is the sum on its D/2 unordered edges. Write q for the diagonal of the original ordered sum. A uniformly random perfect matching includes every edge with probability 1/(D−1). Its expected score m satisfies

    W = q + 2(D−1)m,       |q| ≤ 2D.

Start instead with the D−1 equally weighted round-robin matchings covering all edges once. Fix one vertex and place the others modulo D−1. In round i match the fixed vertex to i and pair i+j with i−j for j=1,...,D/2−1. The unique midpoint modulo the odd modulus proves the edge claim. Thus the mean and every expected additive edge statistic agree with the uniform law.

If any output score S below can independently be bounded by C, then |W| ≤ (2C+26)D. The hypothesis matters. Searching for a small score after centering at m does not bound m. All positive signs give large scores for every round. Only the signs of actual arithmetic populations could supply the missing information.

## Split the law into pairs

Leave rounds at m alone. For each lower score A take its probability times m−A as deficit. For each upper score B take its probability times B−m as surplus. Pair equal amounts greedily until exhausted, splitting masses as needed. Total deficit equals total surplus. Within such a pair the upper round has probability α=(m−A)/(B−A). The pair therefore has the original mean, and combining these mixtures restores the input law exactly.

## Select an arc by first crossings

Overlay the two perfect matchings of a pair. They alternate around even cycles, counting a common edge as a doubled edge. Color vertices left and right alternately in each cycle, indexing the left vertices in cyclic order so that the lower partner is R_i and the upper partner is R_{i+1} within the cycle. Concatenate the cycles. For each left vertex let δ_i be its upper score minus its lower score. These are integers in [−4,4] with sum T=B−A>0.

Repeat the list of length h=D/2 periodically in both directions, with prefix heights F(j+1)−F(j)=δ_j and F(0)=0. Thus F(j+h)=F(j)+T. For integer t let H(t) be the first position ever attaining or exceeding t. It exists because the heights tend to opposite infinities. Then

    H(t+T)=H(t)+h,        0 ≤ F(H(t))−t ≤ 3.

The heights may go backwards. H is still nondecreasing. Rotate the list at a maximum prefix of one period to compute all positive levels through 2T in two forward passes.

Choose an integer length l by randomly rounding m−A to its floor or ceiling with expectation m−A. Choose t uniformly from 1,...,T. Use upper edges on the cyclic interval [H(t),H(t+l)) and lower edges elsewhere. The interval has at most h positions. Subtracting the two overshoots shows that the score increment differs from l by at most 3. The provisional score is within 4 of m.

For a fixed lifted position j put M_j=max_{k≤j} F(k). Its selection condition is t ≤ M_j < t+l. This gives precisely l integer starting levels. As j moves by h, these levels translate by T, so the probability of selecting that position modulo h is l/T, including the empty and full cases. Averaging over l gives α at every position. The provisional edge probabilities are therefore exactly those of the original mixture.

## Repair before using a round

Only the two ends of the arc can cut cycles. In a partially selected cycle the chosen left indices form one cyclic interval. Switching to the next right neighbor on that interval produces one duplicate and one missing right vertex. Keep one copy of each duplicate and give the other left vertex a missing right partner. This changes at most two edges, even if the two cuts land on different cycles. Each replacement costs at most 4 in score. Every repaired outcome is a perfect matching with |S−m| ≤ 12. Removing a dummy edge leaves at most one real site unused.

The provisional multiset is never claimed as a matching. Only one repaired outcome is used at a time. Probabilities average alternative matchings, without summing their endpoint capacity. All opposite- and equal-sign edges are legal in this calculation. It supplies no matching restricted to a particular multiplier graph, nor a guarantee that the edges have negative signs.

## Transfer to successive conductors

On the same [clock](SuccessiveClock.md) give each edge a vector of nonconstant signed period increments. The pointwise [fold bound](OccupancyBand.md) gives total absolute size at most one, by summing the geometric bounds through N. The constant entry has absolute size at most 4/3. Repair removes at most two edges and inserts the same number. Consequently

    Σ_d |E_repaired C_d − E_uniform C_d| ≤ 4,
    |E_repaired constant − E_uniform constant| ≤ 16/3.

These are bounds on expectations. No such individual vector estimate is inferred. In the original ordered normalization, after restoring the exact diagonal, the nonconstant discrepancy costs at most 8(D−1) jointly over all periods. Thus the entire distribution can be made endpoint-disjoint per outcome at a linear price, while keeping the scalar scores near their common mean. The arithmetic estimate remains open.

## Worked examples

At n=900 the full 201 sites plus a dummy have q=W=254, m=0. The raw scores range from −43 to 45 and repaired scores from −10 to 9. The refreshed 91 sites plus a dummy have q=114, W=254 and m=10/13. Their range changes from [−37,37] to [−7,8]. The total nonconstant expectation error is approximately 0.057424 for the refreshed case. Both cases require two edits in some outcomes.

[Table](arc73.csv) · [Python and NumPy](arc73_check.py) · [Lean](MatchingArc.lean) · [Nucleus replay](MatchingArc.log)

Run python arc73_check.py beside grid_check.py. All choices are enumerated with rational probabilities. The last three table columns display floats after exact comparisons. The checker verifies provisional edge marginals, every repaired endpoint, score and expected vector bounds. Sage on Nucleus separately checked 18516 sequence-length choices over all positive-sum jump lists of lengths one through four with jumps from −4 through 4, testing the overshoot and selection counts.

Lean covers scalar mixing, first-step overshoot, subtraction, interval cardinality, edit and expectation bounds and conditional recovery. The graph construction, periodic first-crossing argument and application of the period bound are hand proofs.
