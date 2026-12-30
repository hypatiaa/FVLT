# Complementary ratios reach the old core

[Previous obstruction](WindowGate.md) · [Lean](RatioCycle.lean) · [Nucleus replay](RatioCycle.log) · [Experiment](ratio_check.py) · [Exact cases](ratio.csv)

**Result.** There is a two-ratio construction reaching every region of the band. For each ε > 0 a fixed width H(ε) suffices, for all sufficiently large n, to leave at most εn sites and change W by at most 4H(ε)D. For every fixed H there are also at least c(H)n survivors for large n. These compatible statements leave the uniform signed estimate open. There is no principal-window estimate, RH, GRH or assumed W bound in the argument.

## The split and the new meaning of synchronization

Let V consist of squarefree integers coprime to six in (n,√3 n], D=#V and f=μ on V. W is the full ordered form with kernel 1+[3n²/2 < ab ≤ 2n²]. Put r=(4/3)^(1/3). Split the strip at 3rn²/2 with the middle equality assigned to the lower interval. Their upper-to-lower ratios are r and r². The constant term is counted once. The artificial middle prefix cancels identically, so no new observation has been obtained for free.

Write each site uniquely as r^j t with n < t ≤ rn. Since r⁵ < √3 < r⁶, the available layers are 0 through 5 for t ≤ √3 n/r⁵ and 0 through 4 above it. Here availability means the layer lies in the real band. Integer sites need not coincide at the same t. Partition the base interval into cells of integer width H, omitting any short last cell and a cell straddling the five/six transition. Their images omit O(H) sites. Every remaining cell has images of length r^j H < 2H.

Link layers differing by one or two. In a link use one positive and one negative site in each image of the same base cell. The two positive readings occupy corresponding ratio slots, as do the two negative readings. Pair opposite signs **within** each image. Four distinct sites are consumed. There is no claim of exact irrational coincidence, or that every slot is individually invisible to the original strip. Cost control comes from the local opposite pairs.

## Allocation without reuse

Let c_j be the smaller of the positive and negative counts in layer j of a cell. Six layers give two triangles (0,1,2) and (3,4,5). Five layers give the cycle (0,1,3,4,2,0). Every edge is an allowed ratio. For capacities c in cycle order of odd length m, the doubled load on edge i to i+1 is

    z_i = c_i − c_(i−1) + c_(i−2) − ... + c_(i−m+1).

Indices are cyclic. Then z_(i−1)+z_i=2c_i. Triangle inequalities suffice for the triangles. For the five-cycle, 3 min c ≥ 2 max c suffices. When feasible use floor(z_i/2) links on each edge, consuming fresh sites at both ends. Each vertex uses between c_i−1 and c_i pairs. Its remaining count is bounded by the absolute sign imbalance plus two. If infeasible the experiment fills edges greedily in cycle order. The asymptotic bound can simply discard such cells.

## Coverage argument (hand proof)

Use [Matomäki and Radziwiłł, Multiplicative functions in short intervals, Theorem 1](https://arxiv.org/pdf/1501.04585#page=1) on the real multiplicative functions F(k)=μ(k)[(k,6)=1] and |F|. Their long means are 0 and δ=(1/3)∏_{p>3}(1−p⁻²)>0. For the former, the ordinary prime number theorem in Möbius form suffices. Convolve μ with the indicator of integers 2^a3^b, truncate the latter, and bound the tail by its convergent reciprocal sum. For the latter use the squarefree divisor expansion and count reduced residues modulo six. No square-root rate enters.

For any fixed small η>0, on all but o(n/H) base cells the two counts in every layer are each δ r^j H/2 + O(ηH), in the iterated limit n→∞ then H→∞. Here are details of the sampling step. For each of the six lengths use the nearest integer length in Theorem 1 with a fixed tolerance much smaller than η. The exceptional fraction tends to zero in that iterated limit. Changing endpoints by one costs O(1). A sampled interval with error greater than ηH would give at least a constant times ηH consecutive bad integer starts by shifting right a small multiple of ηH, since each shift costs at most two. These sets are disjoint within a layer because starts are at least H apart. They lie in [n,2n] for sufficiently large n. Summing over the finitely many layers proves the assertion.

Within either triangle the limiting capacity ratio is r² < 2. On the five-cycle it is r⁴ < 3/2. Take η sufficiently small for strict feasibility. Good cells leave O(ηH+1) sites each. Exceptional cells leave at most O(H) each. Choosing η small, then H large and then n sufficiently large gives the stated εn bound. Since D is asymptotic to δ(√3−1)n, this also gives arbitrarily high fixed fractional coverage. The same reasoning applies to the old core, which has positive density. Local pairing alone can achieve this density conclusion. The added result is compatibility with the two ratio links.

## Cost and a fixed-width obstruction

Write g for f zeroed at consumed sites. Each layer image has zero deleted total and at most H deleted pairs. The images are disjoint ordered intervals. Thus any deleted prefix has absolute value at most H. The sharp row sees a difference of two such prefixes. By [EdgeFilter](EdgeFilter.md),

    |W(f)−W(g)| ≤ 4HD,      Σ B(a)² ≤ 4H²D.

At fixed H a linear bound for W(g) is still equivalent to the original bound. Allowing H to grow can give o(n) survivors by a diagonal choice, with no uniform linear cost provided by this estimate.

For any fixed positive integer H assign a separate prime p_d > 2H+3 to every nonzero integer d of absolute value at most 2H. Impose a ≡ −d modulo p_d² and a ≡ 1 modulo six. The Chinese remainder theorem gives a progression coprime to its fixed modulus. A positive fraction of the progression is squarefree by the elementary square-divisor union bound in [TwinRise](TwinRise.md). Every neighbor a+d is divisible by a prime square. Hence at least c(H)n eligible sites have no eligible partner within 2H. They survive any matching with that distance cap, including all the links above. This excludes an O(√n) count argument for fixed H. It supplies no lower bound for the signed residual.

## Checks and scope

Run python -B ratio_check.py beside grid_check.py. Cube and sixth-power comparisons determine exact cell boundaries. The script checks signs, endpoint availability, height and the full sharp form against its boundary expansion. The local comparison pairs freely inside the very same images. At n=1000000 there are 222518 sites including 201457 in the old core, with W(f)=−115046.

|Width|Method|Core sites consumed|All remaining|Height|W(g)|
|---:|---|---:|---:|---:|---:|
|128|Ratio|174410|29898|17|−113343|
|128|Local|178604|25272|17|−115523|
|512|Ratio|187550|15274|48|−115293|
|512|Local|188486|14238|40|−126595|
|2048|Ratio|190814|11250|87|−128391|
|2048|Local|191097|10972|85|−116037|

Lean verifies the finite split after integer thresholding, cycle feasibility, rounding, site counts, conditional transfer and isolation implications. The analytic coverage argument, geometric partition, CRT construction and numerical experiments are separate. No signed cancellation advantage over the local comparison has been established.
