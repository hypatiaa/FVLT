# What a pure complementary cascade can remove

[Lean](CutCore.lean) · [Nucleus replay](CutCore.log) · [Integer test](core143.py) · [Earlier quartet](CutTwin.md) · [Positivity comparison](LiftCost.md)

**Result.** On the full arithmetic band for all sufficiently large n, deleting only complementary pairs cannot make a previously noncomplementary pair complementary. At least 91.88% of sites must survive asymptotically, even before imposing signs and adjacent Ω levels. This rules out reducing to a small remainder by this rule alone. It gives no lower bound on the magnitude of the signed response.

## The invariant and the Lean hypotheses

Use V of squarefree integers prime to six in (n,√3 n], K(a,b)=1+[3n²<2ab≤4n²]. At a current support T let

    C(a,b)=2K(a,b)−3,    D_T(a)=Σ_{b in T} C(a,b).

Erase distinct x,y in T only if K(x,b)+K(y,b)=3 for every b in T. Reach permits any finite such sequence. It relaxes the signed rule for counting. One unsigned pair by itself need not preserve W. A signed CutTwin quartet consists of two such pairs, still eligible sequentially by restriction, and preserves W as a unit.

D_T(x)+D_T(y)=0. Every surviving D is unchanged by symmetry. Hence an anchor a with D_V(a)+max D_V<0 survives every sequence. Suppose both extremes l,u are anchors. Shape requires each site to hit at most one of them (K=2 is a hit). Among sites hitting exactly one, rows have the same pattern as the endpoint on their own side. Specifically, low sites hit u, high sites hit l, each side misses itself, and they hit each other.

Two partners must together hit each extreme once. Thus all previously removed sites were low or high. If a proposed pair complements on the remaining rows, it complements on the two anchors, and hence on every removed row by the pattern. This proves noUnlock. The converse follows by restriction. In particular no new pair appears, even if the order is chosen adaptively.

Let A be the original low sites admitting a partner on V. The finite identity floorBound is

    |V| + 2|T ∩ A| = |T| + 2|A|.

Lean and leanchecker verify this under the stated hypotheses. The following passage to the actual band is a hand proof.

## Checking the hypotheses for large n

Write r=√3. Uniformly for intervals in [n,rn], the site count is density ρ times length plus O(√n), where ρ=3/π². Indeed expand the squarefree indicator by Σ_{d²|a} μ(d). For (d,6)=1, count multiples with cofactor prime to six by length/(3d²)+O(1). Truncate at √(rn), extend the main series with tail O(√n), and use the Euler product. Consequently the scaled extremes tend to 1,r, with maximal gap O(1/√n) including endpoints.

For x=a/n the normalized hit length is

    f(x)=min(r,2/x)−max(1,3/(2x)).

This is positive throughout [1,r]. It increases to x=2/r and decreases thereafter, with maximum r/4. The centered total divided by ρn is 2f(x)−(r−1)+O(1/√n), uniformly. Even after adding the maximal centered total, the limiting values at 1,r are respectively r/2−1 and 4/r−3r/2, both strictly negative. Hence both anchors exist.

For large n, hitting u means x≤2/(u/n)=2/r+o(1), and hitting l means x>1.5/(l/n)=1.5+o(1). They cannot occur together. Two low sites have product below 1.5 in scaled units, two high sites above 2. A low and high hit each other exactly by monotonicity against the actual extreme sites. This proves Shape.

For complementary low a and high b put x=a/n, y=b/n. Their interior cuts 1.5/x and 2/y have the same occupied rank. Both lie in the scaled band up to endpoint gaps. Hence they differ by O(1/√n), giving y=4x/3+O(1/√n). Thus all low candidates lie in [9/8,2/r] up to O(1/√n) at each end. Applying the count above and floorBound gives uniformly in the sequence

    |T|/|V| ≥ 1 − 2(2/r−9/8)/(r−1) − O(1/√n)
            = 0.9188566201… − O(1/√n).

This is an asymptotic floor, with no asserted numerical threshold.

## Exact replay

Run python -B core143.py beside [omegaLocal.py](omegaLocal.py). The script checks both anchors and the outer pattern by extrema, groups equal occupied ranks, then counts capacity by taking the smaller side at each rank. This strengthens the one-side count for these finite examples. It greedily removes signed quartets using adjacent levels and checks that recomputing the pairs yields precisely the surviving old pairs. No additional compatible quartet remains for that order. The greedy count need not be optimal.

    n        sites    no partner   capacity floor   quartets   mass     W
    900        201           183              185          1    −11     254
    2000       447           409              415          4     −7     252
    5000      1117          1028             1043          6      5    −488
    10000     2222          2042             2074         24      8    1346
    100000   22254         20492            20770        226     60   15929
    1000000 222518        205080           207762       2241     58 −115046

The final example has two more quartets than the earlier zipped search because this search considers all initial partners. W and mass are unchanged. The no-partner column counts individually protected sites. The capacity floor also counts unavoidable survivors from imbalanced classes.

## Why the earlier unlocking was real

The 131891 and 131897 pass in CutTwin was an ordinary local match. Its two rows were not required to complement. Replaying it changes the occupied ranks at 131890 and 131892 from distinct to equal. Paid changes can break the invariant. For a local pair x,y the exact centered degree change at a surviving b is −C(x,b)−C(y,b), one of −2,0,2. A useful next estimate would bound the new opportunities created per signed boundary cost. The present theorem does not cover general null vectors or signed cancellation inside the surviving population. No original linear bound, principal window, RH or GRH enters.
