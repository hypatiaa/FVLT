# Growing pairing height with synchronized cuts

[Lean](TwinRise.lean) · [Nucleus replay](TwinRise.log) · [Exact test](twin_check.py) · [Cases](twin.csv) · [Signed phase boundary](EdgeFilter.md)

**Conclusion.** On the sharp product strip there are endpoint-disjoint selections of actual Möbius sites with height tending to infinity and boundary energy at most D. At the same heights there are selections costing at least c n h² for an absolute c > 0. Height alone cannot guarantee the energy estimate. For the synchronized construction the signed residual bound is equivalent to the original open estimate. Neither the principal window nor RH nor GRH enters.

## The two cuts

Use V, D, f, Q and L from EdgeFilter. Thus V comprises the squarefree sites coprime to six between n (excluded) and √3 n (included), D = #V and f = μ on V. Write

    K(a,b) = 1 + [3n² < 2ab ≤ 4n²],   W(f) = Σ_{a,b in V} K(a,b) f(a) f(b).

L omits the diagonal and sums a+b divisible by Q, the least power of two ≥ 4 greater than floor(√3 n)−n. Each omission costs at most two per row, so |L−W(f)| ≤ 4D. We work before logarithmic rounding.

Consider addresses 4x for lower sites x and 3y for upper sites y, both inside

    (9n/2, 8n/√3).

Then x < 2n/√3, y > 3n/2. The lower sites never exceed the upper product cutoff and the upper sites always clear the lower product cutoff. For each row a in V, put t=6n²/a. The two kernel readings are exactly

    K(a,x) = 2 − [4x ≤ t],    K(a,y) = 1 + [3y ≤ t].

This is where the ratio 4/3 enters. An exact coincidence would require 3 dividing x, which V excludes. We only need the short intervals between the two addresses to be disjoint.

## A growing excursion

Choose 2h successive disjoint address intervals, with a lower and an upper site in each. Require μ(x_i)=μ(y_i)=s_i, with s_i=+1 in the first h intervals and −1 in the last h. Match the ith lower site to the (i+h)th lower site, and likewise in the upper band for i=1,...,h. The same-sign readings across the bands are synchronized observations. Only the opposite-sign pairs within each band use matching capacity. Every selected site occurs exactly once.

Set g to f with selected sites zeroed and r=f−g. In site order the selected prefix rises to h and falls to zero twice. For B(a)=Σ_b K(a,b)r(b) the constant terms sum to zero, giving

    B(a) = Σ_i s_i ([3y_i ≤ t] − [4x_i ≤ t]).

At most one interval can contain a mismatch. Hence |B(a)| ≤ 1 and E = Σ_a B(a)² ≤ D. Symmetry (EdgeFilter.expand) gives

    W(f)−W(g) = Σ_a (f(a)+g(a)) B(a),
    |W(f)−W(g)| ≤ 2D,       |L−W(g)| ≤ 6D.

This accounts for all interactions, including those with unselected sites. A height-four stack on the unused sites adds at most eight to each boundary reading by EdgeFilter.interval and sweep. The combined height differs from h by at most four, E ≤ 81D and |L−W(g)| ≤ 22D with the combined remainder.

## Why the height can tend to infinity (hand proof)

We first show that every fixed open interval (αn,βn), 0 < α < β, contains a positive proportion relative to n of each sign among squarefree integers coprime to six, for all sufficiently large n. No estimate for the difference of those counts is needed.

Choose 1 < ρ < β/α. We can find squarefree coprime-to-six multipliers A,B of opposite Möbius signs with 1 ≤ A/B < ρ. Here are details to avoid assuming a prime gap estimate.

* Group primes above 5 into half-open bins [ρ^j,ρ^(j+1)). For each bin with at least two primes write p,q for its smallest and largest. The sum of log(q/p) diverges. Indeed the smallest primes contribute a convergent geometric upper bound to the reciprocal sum. The other reciprocals per bin sum to at most (q−p)/p ≤ ρ log(q/p). The divergence of prime reciprocals follows since otherwise the finite products of (1−1/p)⁻¹ would be bounded by exp(Σ 2/p), although by expansion they dominate arbitrarily long harmonic sums.
* Multiply q/p from distinct bins until the product first reaches 5. The overshoot factor is less than ρ. Take A to be the product of the q's and B to be 5 times the product of the p's. These have the required parity and ratio.
* The common cofactor interval (αn/B,βn/A) has length λn for some λ>0. Take z ≡ 1 modulo M=6AB. Of the λn/M+O(1) candidates, at most λn/M times Σ_{d≥2}1/d² plus O(√n) fail squarefreeness. Indeed d² dividing z requires d coprime to M and then specifies one progression modulo Md², with d bounded by O(√n). The series is strictly below one by comparison with Σ 1/(d(d−1)). Thus linearly many z work. For each, Az and Bz have opposite signs in the target interval. Each sign has linearly many distinct sites since each output can arise from at most two multipliers.

For any fixed h, choose h disjoint open subintervals with closures inside (4.51,4.54) and h more inside (4.58,4.61). Multiply these intervals by n. Apply the preceding argument to each interval divided by four and by three. Both bands lie in V after imposing squarefreeness and coprimality. The required signs exist simultaneously for all sufficiently large n. Taking the largest feasible h with these two windows (or zero if none) therefore gives h(n) → ∞. No rate or positive density of synchronized steps is claimed.

## Same height, high energy

Keep only the lower pairs from this last construction. For every a with 4.54n < 6n²/a < 4.58n the lower cut has passed exactly the positive steps. Now B(a)=−h. The interval (6n/4.58,6n/4.54) lies inside the row band and contains ≥ c n eligible rows by the preceding counting argument. Thus E ≥ c n h². These two constructions use the same lower sites in separate comparisons. They cannot be combined as independent credits. This disproves a height-only energy guarantee for arbitrary disjoint selections. It does not settle the behavior of the clipped greedy path on the actual arithmetic population.

## Exact checks and limits

Run python -B twin_check.py beside edge_check.py, cross_check.py and grid_check.py. The numerical sweep takes the whole open address range split at 4.56n, greedily closes an interval when both site types appear with the desired sign, and truncates both lists to equal size. This differs from the narrower windows of the existence proof. All quantities are integers. At n=1000000, D=222518, W(f)=−115046 and L=−394694.

|Selection|Pairs|Actual height|Peak absolute B|E|W(g)|
|---|---:|---:|---:|---:|---:|
|Synchronized|3838|1919|1|3267|−115236|
|Lower only|1919|1919|1919|13035938125|−100452|
|Synchronized plus unused stack|95963|1923|9|2081312|−113945|
|Greedy cap 4|98773|4|8|2181325|−113753|
|Greedy floor fourth root|109330|31|62|112923621|−95137|
|Greedy cap 1919|111230|378|378|6240950083|3364|

Lean checks the two band inequalities, rescaling, row algebra, disjoint mismatch and energy estimates, plateau cost and conditional transfer. TwinRise.joint states the finite combination explicitly. The arithmetic existence proof, assembly of sites and the computational cases are separate. Neither small energy nor large energy alone establishes the size of the signed residual. For synchronized pairs, proving |W(g)| = O(n) is still as strong as proving |L| = O(n).
