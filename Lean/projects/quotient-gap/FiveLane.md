# Five signed lanes for the reconstructed strip

[Lean](FiveLane.lean) · [Nucleus replay](FiveLane.log) · [Exact experiment](five178.py) · [Signed reconstruction](SignedArc.md)

## What can be dropped

Keep the actual combination S_m of signed product rotations from SignedArc at m=ceil(2 log₂ n). There is a five-coordinate summary per block of K consecutive sites in a specific order. If C_K is the combined signed expression below and D is the number of sites, then

    |S_m − C_K| ≤ 2 + KD/4,     |W₀ − C_K| ≤ KD/4.

In particular K=floor(√n) leaves O(√n) blocks and costs at most n^(3/2)/4 in W₀. More generally for fixed 0<δ<1 choose K=floor(n^(1−δ)). A bound O(n^(2−δ)) for the one expression C_K is then necessary and sufficient for the same bound on W₀. This does not prove that estimate. At linear scale this worst-case error only permits bounded K. No estimate on individual rotations enters.

## Ordering the original sites

Use the squarefree sites n<x≤√3 n coprime to six with weights μ(x). Put h=log(2/√3) and write

    log(x/n) = log(3/2)/2 + (j+t)h,    0<t<1.

The five labels j=−2,0,2,−1,1 are named A,B,C,D₁,E respectively. They suffice since (3/2)(4/3)^(−2)<1 and (3/2)(4/3)^3>3. No site lies on a division because (3/2)(4/3)^j has odd valuation at two and cannot be a rational square. Sort by folded time t for even j and 1−t for odd j. Times within a parity cannot tie for distinct sites since their ratio would be a nontrivial integral power of 4/3, impossible by coprimality. A mixed tie gives xy/n²=(3/2)(4/3)^k for an integer k. If k≤0 its valuation at three is positive, and if k≥1 its valuation at two is positive. Both contradict coprimality. The program compares exp(2h times folded time) by rational arithmetic.

## Exact signed combination

Use the letters also for the signed totals. Let M be their sum. Write

    Q = M² + B² + 2AC + 2D₁E + BE + CD₁ + AE + BD₁.
    area(x,y) = E(x)(A−B)(y) + D₁(x)(B−C)(y)
              − E(y)(A−B)(x) − D₁(y)(B−C)(x).

Divide the ordered list into disjoint consecutive blocks of at most K sites, with five signed totals v_i per block. Compute

    C_K = Q + Σ_{i<j} area(v_i,v_j).

This takes a single pass by pairing each new block with the running prefix. Keep Q and the oriented sum together. The full product strip tests 0<j₁+j₂+t₁+t₂<2. Both product equalities are impossible by the coprimality exclusions. Same-parity labels contribute only for label sum zero. For mixed labels, AE and BD₁ require the odd site earlier, BE and CD₁ require it later. Centering twice the ordered counts around the complete products gives exactly Q plus the sum of areas at K=1. This includes the diagonal. Every site is assigned once. Bilinear summation is not a disjoint matching.

Bilinearity leaves only internal areas on replacing each block by its total. Within one block the absolute cost is at most the even mass times the odd mass, at most one quarter of the squared block size. Sum this over blocks and use D≤n. The coefficient 1/4 is sharp for unrestricted streams of equal numbers of positive E steps followed by positive A steps. No arithmetic saturation is claimed.

## Checks and limits

Lean verifies the same and mixed time comparisons, centering algebra, concatenation, block decomposition and absolute error for finite streams. The log-coordinate embedding, tie exclusions, identification of the stream with the arithmetic matrix and asymptotic specialization are hand deductions. SignedArc separately proves the error 2 for the arithmetic reconstruction.

Exact integer range sums agreed with the full stream at n=1 through 300 and the seven larger-test inputs listed in the script (40 also occurs in the first set). These are 307 tests at 306 distinct cutoffs. The table uses K=floor(√n).

| n | W₀ | Q | all areas | between blocks | omitted | sum of per-block integer caps |
|---:|---:|---:|---:|---:|---:|---:|
|900|254|194|60|10|50|1460|
|2000|252|−188|440|407|33|4852|
|5000|−488|−217|−271|−177|−94|19497|
|500000|21724|26920|−5196|−5298|102|19636326|

At 2000 dropping the signed area would even give the wrong sign. The remaining obligation is a power saving on Q plus the between-block area for the actual five arithmetic streams. No principal window, RH, GRH or original cancellation estimate is used.
