# Keep one endpoint alongside the product

[Lean](JointFold.lean) · [Replay](JointFold.log) · [Integer experiment](joint123.py) · [CrossFold](CrossFold.md) · [Folded](Folded.lean)

CrossFold measures the interaction of the two product classes modulo three. To retain the missing information, refine the entire square of the ordered sum. At modulus m=3·2^j label each ordered term (a,b) by (a mod m, ab mod m). Since a is a unit, this is equivalent to recording both endpoint residues. No change in weight or in the product strip is needed.

## Terminal cost

At equal product p all squarefree factorizations have the same sign, since the total prime exponent count of p fixes the parity. For example swapping the two factors doubles an off-diagonal term before squaring. The missing endpoint can be restored by the extra residue above. For m larger than every site, only identical ordered terms remain together.

Write E(m) for the sum of the squares of the signed cell totals. The terminal energy is exactly the sum of individual squared weights, at most 4n² for at most n² ordered terms of absolute weight at most two. This applies to the squarefree sites coprime to six in (n,√3 n], since that interval lies in (n,2n). The terminal estimate uses no cancellation assumption.

## What remains

The initial charge is W²−E(3), computed directly from interactions in different initial cells. Each subsequent charge is the sum of products of weights for ordered interactions together at m and separated at 2m. Thus it equals E(m)−E(2m). This is the signed split calculation behind the cost method in Folded, now applied to the joint address. The Lean file proves the calculation directly.

For a terminal M, write P for the sum of positive parts of the initial charge and each whole-level charge through the split into M. This clips after aggregating all cells in each level. If P ≤ C n² uniformly, then W² ≤ (4+C)n². Proving that hypothesis independently remains open. Each interaction has at most one first separation. Distinct interactions can share a site. No matching capacity is claimed or spent.

## Exact finite checks

The Python experiment uses the ordered Möbius product with weight 1 plus the bonus for 3n² < 2ab ≤ 4n². The product-only column groups by exact product. The joint column groups by the terminal address.

|n|M|W|product-only energy|joint energy|P|
|---:|---:|---:|---:|---:|---:|
|450|1536|68|48380|23722|6792|
|899|3072|240|194852|94794|107418|
|900|3072|254|195176|94920|116550|
|901|3072|352|194812|94890|174294|
|1800|6144|104|772256|373108|241408|
|3600|12288|149|3137045|1500859|1638952|

At 900 the initial and successive charges are 33208, 0, 16290, −108570, 57612, −10612, −27772, 8812, 628, 0, 0. Their signed sum is −30404. Adding 94920 gives 64516 = 254². Reducing the terminal energy changes the earlier charges, so this reduction alone gives no net gain.

The table is computational. Lean checks the general algebra and conditional transfer. No original bound, principal window, RH or GRH is used.
