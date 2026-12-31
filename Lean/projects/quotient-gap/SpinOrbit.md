# Farey mirrors, quaternion rotations and the missing scalar

[Lean](SpinOrbit.lean) · [Kernel replay](SpinOrbit.log) · [Exact enumeration](spin119.py) · [Earlier mirror](MirrorSix.md)

Use signed turns before reduction. The mirrors x ↦ 1−x and x ↦ 2−x compose to one whole turn. For adjacent Farey addresses a/b and c/d with bc−ad=1, reflecting first about a/b then c/d adds 2/(bd). Taking 0/1 and 1/6 gives 1/3. With x=p/(2n²) and integer products, even allowing an integer wrap requires bd to divide 4n². More generally, a positive product difference at h/(3·2^j) turns with 3 not dividing h requires 3 to divide n. Whole turns preserve this obstruction. This concerns exact product transport, not Fourier evaluation at those frequencies.

## Quaternion model

In the plane x+y+z=0 use the axes of B=(0,1,−1) first and A=(1,−1,0) second, regarded as pure quaternions. Each normalized axis acts by a half-turn in space, restricting to a reflection in the plane. Their dot product after normalization is −1/2. As unoriented lines their separation is 1/6 of a turn. Choose orientation to make the step positive. The axis interpretation is geometric. Lean checks the product AB/2 = Q=(1+i+j+k)/2, its unit identity, Q³=−1, the sign invariance of conjugation, and the action (x,y,z) ↦ (z,x,y).

For e=(1,−1,0), the three weighted vectors sum to (r−t,s−r,t−s). They cancel exactly when r=s=t. Adding u to every weight is invisible to this sum and changes the scalar total by 3u. The third coordinate need not be discarded. The invariant direction (1,1,1) retains the sum, but retaining it supplies no estimate.

## An actual disjoint example

Take n=1800, V the squarefree sites coprime to six in (n,√3 n]. Use the ordered Möbius sum with strip weight 1 plus the bonus for 3n² < 2ab ≤ 4n². A single unordered edge below packages its two prescribed orders. No site is used on a second edge.

|edge|product|weight including both orders|
|---|---:|---:|
|1867 × 2495|4658165|−2|
|2515 × 2711|6818165|−2|
|2935 × 3059|8978165|−2|

The step is 2160000, exactly one third of 2n². Lean checks the endpoints, spacing, actual Möbius weights with strip, vector cancellation and scalar −6 in separate declarations. Counting each unordered edge only once instead gives −3 with the same vanishing vector. Uniqueness of the displayed factorizations in V is checked by enumeration.

## Census and limits

Group distinct products by 3p modulo 2n², with ordered weights accumulated once per ordered pair. The following counts are Python results. Complete groups can share sites, so these are not disjoint matching budgets.

|n|singletons|two positions|three positions|balanced complete groups|complete scalar|full W|
|---:|---:|---:|---:|---:|---:|---:|
|899|20077|0|0|0|0|240|
|900|18742|660|5|0|6|254|
|901|20091|0|0|0|0|352|
|1800|73866|2598|22|1|−17|104|

Within a triple a shared squarefree site a would divide 4n² and hence 2n, impossible for n<a<2n. Distinct triples at 900 share 1073 and 1439. At most one position per triple can carry the strip bonus because its width is smaller than the step.

The rotation detects differences while the scalar sum sees the common part. An independent arithmetic bound on the total common part and incomplete groups is still needed. The example disproves an inference from vanishing rotating component to vanishing mass. It does not disprove O(n). No original bound, principal window, RH or GRH is assumed.
