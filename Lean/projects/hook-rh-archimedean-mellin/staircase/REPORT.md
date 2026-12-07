# The actual Hook-RH staircase Gaussian moment

7 December 2026. This joins the [all-rank QR law](../qr/all-rank/REPORT.md) to the [Hook-RH Mellin interface](../REPORT.md). No RH or GRH assumptions enter.

## Evaluating the negative staircase

At stage \(j\le m\), the numerical formulas checked in Lean give \(q=m-j\), \(B=\mathrm{halfGap}-t/2-1\), and \(\Delta=\mathrm{gap}\), with the original natural-number subtractions. The multiplicity is \(B\) at height \(q\), \(\Delta-1\) at smaller positive heights, and zero above \(q\). Height zero has determinant one. The ambient size is the cardinality of the original second-factor index, \(r+(t-9m-1-r)\), also with natural-number subtraction. In particular \(q\) is strictly smaller than the ambient size.

The evaluation of the integer polynomial on the complex entries is

\[
P(Z)=\prod_v \left(\det(Z_{v,[q]})^B
              \prod_{1\le h<q}\det(Z_{v,[h]})^{\Delta-1}\right),
\]

where \(Z_{v,[h]}\) keeps the first \(h\) rows and first \(h\) columns, in their original order. The five polynomial signatures and bodies were compared against the pinned source after normalizing whitespace. The colsMinus arithmetic uses a record of the original numerical fields and inequalities. Lean proves the formula for those fields and any finite family of place weights. At \(j=m\), the evaluated polynomial is one. [Pinned highestPoly](https://github.com/leanprover-community/riemann-hypothesis/blob/c5a6c91c7753bcd3e11563c6637b538ecf31b89c/src/Lib/GLn/SchurModule/Basic.lean#L220-L222) · [Pinned column-count theorem](https://github.com/DataDotFoundation/Hook-RH/blob/4538757eb0ba0c5b9de6cdaca481639cc2c12858/HookRH/Rewrite/InfinitePlaces/StaircaseColumns.lean#L36) · [Detailed source provenance](UPSTREAM_PROVENANCE.md)

## The moment on the ambient samples

[LeadingGaussian.lean](LeadingGaussian.lean) proves that the leading blocks retain the independent complex Gaussian law, even for different ambient sizes at different places. [StaircaseQRTransport.lean](StaircaseQRTransport.lean) supplies the actual joint law on these blocks, matching the positive QR diagonal in bottom-to-top order with the Haar product measure and independent Bartlett radii.

The squared staircase weight on the compact product of the unitary groups is continuous and integrable. It is one at the tuple of identity matrices. Since Haar gives every nonempty open set positive mass, its integral is positive. This checks the angular normalization used in the previous conditional theorem. [StaircaseAngular.lean](StaircaseAngular.lean)

For the actual QR diagonals, put \(\widetilde\eta_{u,v}=\eta_{u,v}-f^{-1}\sum_{v'}\eta_{u,v'}\), with \(u\) counted from the bottom. Lean proves integrability when \(B+1+\Delta u+\widetilde\eta_{u,v}>0\) at every coordinate. It evaluates the ratio of the polynomial-weighted moment to its normalizing integral as

\[
\prod_{u<q}\prod_v
  \frac{\Gamma(B+1+\Delta u+\widetilde\eta_{u,v})}{\Gamma(B+1+\Delta u)}.
\]

[ConcreteStaircaseMellin.lean](ConcreteStaircaseMellin.lean) joins the Gaussian law and angular positivity. [AmbientMellin.lean](AmbientMellin.lean) lifts the ratio back through the leading-block marginal. [HighestPolyStaircaseMellin.lean](HighestPolyStaircaseMellin.lean) supplies the evaluated polynomial and the pinned negative-descent arithmetic, including the terminal stage.

## Replay boundary

[The Scout receipt](SCOUT_REPLAY.txt) records source hashes, warnings-as-errors compilation, kernel checks, and axiom queries. This replay uses Lean 4.35.0 and the checked local QR and Mellin libraries. The standalone theorem uses the upstream polynomial definition bodies under a separate namespace and the source-derived arithmetic hypotheses.

The separately staged exact-import adapter is source-only. It begins with HookRH.Rewrite.InfinitePlaces.FrameConstant, which imports the pinned upstream New.Data and staircase results. Scout did not have the pinned Lean 4.37.0-rc1 build and the exact dependency-cache lookup returned HTTP 404. That import remains the first unchecked step of a direct upstream replay. The separate marked periodLift and glue kernel identity remains open.
