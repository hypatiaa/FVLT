# The two factors can both exceed the square root

[Lean](ScaleSplit.lean) · [Kernel replay](ScaleSplit.log) · [Finite check](scale99_check.py) · [Data](scale99.csv)

[Lemma 3.5 of Matomäki et al.](https://arxiv.org/pdf/2411.05770v2#page=29) uses a factor in (M,2M] with M at most √X in part (i). This restriction leaves room for both factors to exceed √X.

For integer X ≥ 100 put R = floor(√X). Choose 1 ≤ U ≤ R and J with R ≤ 2^J U. In the large term of [TypeTwo](TypeTwo.md) only ordered pairs (d,q) above U in both coordinates contribute. For X < dq ≤ 3X use these disjoint assignments.

* When d ≤ 2R take d as the first factor.
* Otherwise take q as the first factor and retain the cutoff d > 2R in the other coefficient. Since 3X ≤ 4R², q ≤ 2R.

Double U until reaching R, clipping the last step at R. Append (R,2R]. Every block has lower scale M between U and R. Take U ≥ X^ε when applying the paper's lower scale condition. For m in a block, the other factor lies in (X/(3M),3X/M]. The clipped coefficients retain the [frequency bound](PartnerBand.md) because intersecting intervals only changes endpoints. The frequency lemma may require more doubling steps than this partition.

ScaleSplit.rebuild preserves the signed twist for any finite pair set and product test supported up to 3X. ScaleSplit.combined bounds its square by 2(J+1) times the sum of block squares. Thus a common integrated block budget E would cost at most 4(J+1)² E overall. This last integration is a hand consequence for measurable square-integrable blocks. The block estimates themselves remain open in Lean.

At X = 900 and U = 30, the strip has 1,111 ordered candidate pairs before zero coefficients. All have both factors above √X. There are 937 direct and 174 exchanged assignments. The two signed character sums are 30 and 6. The script checks 21 cases including adjacent scales.

An ordered pair is charged once. Different pairs may share factors or products. This proves no disjoint matching of individual endpoints. It uses no principal-window bound, RH or GRH and does not settle the correction term or uniform cancellation of W(g).
