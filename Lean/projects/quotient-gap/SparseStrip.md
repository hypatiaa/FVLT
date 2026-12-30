# A sparse signed strip with one error budget

**Uniform reduction.** For any integer n ≥ 1 and any surviving signs on distinct integer sites in (n,√3 n], the ordered product form has an adaptive representation on O(√n) distinct sites from the input, with error at most 12n. The sum of signs is exact. An original site belongs to just one group. The construction reads the input and uses local signed differences. It requires no value or bound for the original form.

**Open.** The resulting weights are multiplicities. Proving a linear bound for this sparse form is still necessary up to a linear error. The construction uses neither the principal window nor RH or GRH.

## Which part of the proof strategy transfers?

The [two-profile crossing argument](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/Bezout.lean#L65-L79) handles disjoint inputs and rescales their contributions to a quadratic crossing. The [balanced clock](GainBand.md) uses a choice with controlled average. Here disjoint groups and a choice with zero mean change control the signed error through a whole sweep. The choices depend on the signs. This avoids the [fixed linear measurement obstruction](ProbeRank.md) for a single form. It does not approximate the entire operator from sublinear input readings.

## Construction

Write H(a,y) = [3n² < 2ay ≤ 4n²]. The form W is the square of the total mass plus the ordered sum with mask H. Start with unit signs g, ignoring zeros. Use integer bins of width b starting at n+1. Split bins at both thresholds for H(a,a), using the two bits [2a² > 3n²] and [a² > 2n²]. The resulting intervals are cells. On a cell squared, H is constant because the product is monotone in both variables. At most two extra cells are created.

Process cells left to right, negative sites then positive sites in each cell. For a nonempty group I of m sites of sign z, replace the group by one of its own sites of weight zm. The positions keep their original clock ticks. At most 2(ceil(n/b)+2) representatives remain. Indices in separate groups never collide. A multiplicity encodes the original labels, giving no new matching capacity.

Let v be the current signed weights, including earlier representatives. For a candidate a in I set

    f(a) = 2z Σ_y v(y) H(a,y)
    δ(a) = m f(a) − Σ_{t in I} f(t).

This is the exact change in the form. The constant term does not change. In the strip, the ordered cross contribution gives the factor two, while the self-cell contribution stays fixed because the mask is constant and the replacement preserves its mass. Equivalently the quadratic term in the change vector is zero. Including the current cell in f therefore has no effect on δ. Processing its two polarities against the same pre-cell weights is valid.

## Why errors do not accumulate

Between two candidate rows the lower and upper reciprocal boundaries each move by at most 2b. For c equal to 1.5 or 2 the displacement is c n² |a−t|/(at). Each changed half-open interval meets at most three original width-b bins. Each bin contains at most b units of absolute mass even after compression. Hence the spread of f is at most 12b. Each δ is bounded by 12b² and their sum over I is zero.

Start r at zero. Choose the candidate minimizing |r+δ|, breaking ties by increasing address, and update r by δ. When r is nonnegative there is a nonpositive δ, and conversely. Opposing signs keep the absolute result within the larger of the two magnitudes. By induction |r| ≤ 12b² throughout. This budget is charged once for the entire sweep. No absolute sum over moves is needed.

Only differences of the reciprocal prefix readings affect the decision, since adding a constant to all f values cancels. The script uses prefix sums on prior representatives and the remaining original sites. It evaluates the original W separately after choosing the representatives. At b=floor(√n), the final weighted form Q satisfies

    |Q−W| ≤ 12n.

Thus |Q| ≤ Cn would imply |W| ≤ (C+12)n, with the reverse implication by symmetry. Nothing here forces the first estimate. All-positive input would retain a quadratic constant term.

## Worked clock and arithmetic checks

At n=900 the refreshed input has 91 sites. On the same 12288-tick clock it becomes 30 weighted sites with total −11. The original form is 254, the new one 258. The peak absolute running error is 16 even though the sum of absolute changes is 152. Sage on Nucleus independently re-evaluated every candidate by the full quadratic form as a check. FVLT MultiscaleSignedEnergy confirmed the total square 121 and weighted diagonal 355.

The sum of absolute changes in the individual conductor contributions is 13037/128. Their signed sum is just 4. For example the last three new contributions in increasing period are 21/4, 299/4 and −8. The constant is still 484/3. This controls the signed aggregate only. The [exact table](sparse71.csv) gives all the n=900 representatives as address@weight and the conductor list in periods 3,6,...,12288.

At n=1000000 the refreshed 87260 sites become 1470. W is −115902 and Q is −116090, a change of −188. The weighted diagonal rises to 5404000. The original unit-weight diagonal estimate cannot be carried over. In fact the squared weights sum to at least the square of the original active count divided by the number of representatives. Any proof on dense populations must account for cancellation against this larger diagonal.

[Lean](SparseStrip.lean) · [Nucleus replay](SparseStrip.log) · [Exact reproduction](sparse71_check.py)

Run python sparse71_check.py beside grid_check.py with NumPy installed. The [refresh rule](GapRefresh.md) and the full population are tested separately. The Lean file verifies reciprocal displacement, finite centering and spread, the steering step, greedy choice, scale and conditional transfer. The geometric bin count, application to the ordered form and induction over the sweep are hand arguments. These calculations certify no endpoint matching beyond the disjoint allocation of original labels.
