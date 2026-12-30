# Joint odd characters, rotation and positive measurements

[Lean](OddJoint.lean) · [Nucleus replay](OddJoint.log) · [Cases](odd.csv) · [Reproduction](odd_check.py) · [Earlier grid](SmallGrid.md)

The odd–odd channel restores relative residue orientation. On the interior of the previous grid its aggregate vanishes. The complementary coefficient remains −1. The uniform linear bound on L is open. No principal-window estimate, RH or GRH is assumed.

## Direction comes first

The FVLT rotation sign selects the direction of travel in exp(π i s). Reversing s conjugates the step. Multiplying the phasor by −1 would add a half-turn. Two horizontal readings can recover a product of vertical coordinates,

    cos(π(s−t)) − cos(π(s+t)) = 2 sin(πs) sin(πt).

In the three-tooth arithmetic measurement, the complete row at odd a > 1 reads 2μ(a) by [AxisDepth.readRow](AxisDepth.lean). Two such row readings therefore give 4μ(a)μ(b). The Möbius values here are outputs. A negative reading does not prescribe a pen direction. Character parity below refers to negating a residue, a separate operation.

## What the joint measurement adds

Let H = floor(√3 n), n ≥ 4, and let V consist of squarefree integers coprime to six in (n,H]. Take a < b once, excluding Q dividing a+b where Q is the least power of two ≥ 4 exceeding H−n. Write w = 1 + [3n² < 2ab ≤ 4n²]. Then L = Σ 2wμ(a)μ(b), counting both orders. No second matching allocation is made. Sites occur in the original quadratic form and no disjointness of that whole form is assumed.

At moduli 4·2^i and 3·3^j select even or odd characters on the unit ratio b/a. With x,y the local character values at −1, the two equal-parity filters sum to

    ((1+x)(1+y)+(1−x)(1−y))/4 = (1+xy)/2.

Twisting by the nontrivial real characters modulo 4 and 3 bijects even and odd local families at every level. Write χ₁₂ for their product, +1 on 1,11 modulo 12 and −1 on 5,7. The ratio contributes σ = χ₁₂(a)χ₁₂(b). For cumulative projectors the odd–odd value is σ times the even–even value. The multiplier is independent of level, so this holds after taking successive differences on both axes. Higher-level orthogonality comes from the full families.

At the matched level cutoff 12·2^i·3^j ≤ 2H, write K for the previous even–even grid. The joint kernel is (1+σ)K. Opposite residue orientations vanish and aligned orientations double. Removing the joint principal term leaves (1+σ)K−1. On every complete active rectangle K = 0, so the full absolute weight survives in the complement. The [previous count](SmallGrid.md) places all but O(n log n) early pairs in this interior. At the exact conductor cutoff the even–even level-zero factors have conductor one, whereas the odd factors start at 4 and 3. The joint response is then K_exact + σK. The same interior conclusion holds. These claims concern the aggregate kernel, not every individual character.

At n = 900 the level sums EE = −12,264 and OO = 11,936 give −328, with complement −332. At 10,000 they instead reinforce, giving −120,904 − 208,712 = −329,616. Subtracting the respective complements always gives L by algebra. Run python -B odd_check.py alongside grid_check.py, grid.csv and fold.csv. The script compares the two local orientations against χ₁₂ for every pair and checks both conductor conventions.

## Convert the measurement to positive quantities

Use one pass over the same unordered edges. For a,b in V exactly one square below is nonzero.

    P = Σ w(μ(a)+μ(b))²       M = Σ w(μ(a)−μ(b))²
    A = Σ w(μ(a)²+μ(b)²) = 2Σ w
    P−A = L                    M−A = −L.

Here A is a local energy baseline, distinct from the diagonal in the earlier character calculation. Therefore |L| ≤ B is equivalent to the two upper bounds P ≤ A+B and M ≤ A+B. Positivity alone gives only |L| ≤ A. The two upper bounds can also be written as a single upper bound on max(P,M). This is an exact reformulation and uses no duplicated endpoint allowance.

| n | P | A | M | L |
|---:|---:|---:|---:|---:|
|900|58,280|58,276|58,272|4|
|2,000|287,332|287,662|287,992|−330|
|10,000|7,131,556|7,132,922|7,134,288|−1,366|

## What the other proof routes supply

The [GLn definition](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Hecke/Defs.lean#L12-L15) asks for some nonnegative compactly supported test for each character and tolerance. It gives an eventual one-sided prime estimate with a main term and a test-dependent square-root allowance. [Theta](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Theta/WeilInequality.lean#L9-L30) uses a weighted autocorrelation. [The crossing step](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/Integrals.lean#L103-L112) assumes an aggregate inequality before balancing the two costs. The transferable calculation here is conditional. If both excesses admit the same uniform upper bound C(1/h + h n²) at h=1/n, then |L| ≤ 2Cn. The missing input is a uniform comparison for these actual sharp, weighted edge tests. The source does not supply it. No external RH claim is certified here.

[Alpöge parity averaging](GaussShift.md) is the closer algebraic match. It explains the two parity filters. The modular-form vanishing step has no established counterpart for this strip. [Liu–Sernau comparison](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L87-L105) requires a spanning family with quantitative norm control. Twisting by fixed signs is an isometry and does not supply that gain.

## Why a main term and positivity both matter

Take equal groups of m sites congruent to 1 modulo 12 in the scaled intervals (1.01,1.10], (1.60,1.65], (1.30,1.36], respectively, multiplying by n. Each has linearly many eligible sites for large n. Indeed for interval length Y the class has Y/12 + O(1) sites and deleting multiples of prime squares p² for p ≥ 5 costs at most (Y/12) Σ_{k≥5} 1/k² + O(√n) by CRT. Use +1 on the first group and −1 on the second, or +1 on the third and −1 on the second, zero elsewhere. Both controls have zero sum and zero χ₁₂ sum.

Before exclusions the ordered strip form has value −2m² for the first contrast and +m² for the second, by the interval products. Diagonal and late exclusions change either value by at most 8m since each row loses at most two terms of size at most two. Thus centering in these two modes and adding a bounded diagonal correction cannot give a uniform positive form on all controls. These are deliberately artificial controls. The actual Möbius problem remains open.

Lean checks the rotation identities, row product, odd projector, parity algebra, interior implication, recovery, energy identities, conditional balance and scalar block estimates. The character indexing, interval and density arguments are hand derivations. Python separately checks the finite data. No numerical observation is used to infer a uniform estimate.
