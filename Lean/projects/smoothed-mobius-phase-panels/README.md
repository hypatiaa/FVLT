# Lean bridge for the phase-aware panels

[SmoothedMobiusPhasePanels.lean](SmoothedMobiusPhasePanels.lean) formalizes the analytic certificate that sits between the Taylor coefficients and the bound for the principal-character reciprocal. It uses the Nucleus v36 toolchain, Lean 4.35.0 and Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679. [Axiom audit source](PhasePanelsAxiomAudit.lean)

The target-module kernel replay passed against the pinned imports. All 15 public theorems use only the standard axioms propext, Classical.choice, and Quot.sound. The SHA-256 in the receipt matches the saved Lean source. [Nucleus replay and axiom output](PHASE_PANELS_NUCLEUS_REPLAY.log)

## What the module proves

- **circle_average_filter** proves the exact finite root-of-unity average for a rotating mode.
- **norm_series_sub_folded_le** proves that the Taylor series and its polynomial with folded coefficients differ by at most
  \[
  \frac{M q^m}{1-q}\left(1+\frac1{1-q^m}\right)
  \]
  when the scaled coefficients satisfy \(\|a_n\|\le Mq^n\), \(0\le q<1\), and the normalized argument has modulus at most one. The proof bounds the missing tail and the coefficients aliased into the retained modes.
- **principalThree_reciprocal_of_folded_series** combines that error bound with the signed complex projection to prove \(\zeta(s)\ne0\) and \(\bigl|1/((1-3^{-s})\zeta(s))\bigr|\le1/\mathrm{floor}\). The hypotheses explicitly include the Taylor representation, coefficient envelope, and phase inequality.

This module has no RH or GRH hypothesis. The remaining Taylor sample enclosures, rectangle coverage, Hardy sign bracket, and assembled Mellin cutoff remain in the separate Sage certificate. The companion packages below supply verified inputs for the original first rectangle and the later joined rectangle. The uniform cancellation estimate remains open. [Phase-panel evidence](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/evidence/smoothed-mobius-phase-panels/) · [Exact panel data](smoothed-phase-aware-sage.json)

## The two poles in centered coordinates

Write \(\Lambda(s)=\pi^{-s/2}\Gamma(s/2)\zeta(s)\) away from its poles, and use the centered coordinate \(u=2s-1\). Lean proves the reflection of \(\Lambda((u+1)/2)\) under \(u\mapsto-u\). It also proves the exact principal parts

\[
\Lambda((u+1)/2)=G(u)+\frac{2}{u-1}-\frac{2}{u+1},
\]

with \(G\) entire, and proves the two punctured limits separately. The residues in the \(u\)-coordinate are \(+2\) at \(u=1\) and \(-2\) at \(u=-1\). These are the completed function’s poles at \(s=1\) and \(s=0\), expressed in the centered coordinate.

## First-sample continuation

Scout verified both complete 691,008-term short sums and both 1,537-node contour grids. `firstSampleBox_certified` supplies the exact original box at one fixed sample point. The later companion packages supply the full first-panel and joined-panel certificates. The uniform cancellation bound remains open. [Certified theorem](compact-replay/FirstSampleCompactFinal.lean#L5) · [Independent target replay](compact-replay/final-box-kernel-replay.log) · [Exact source and receipt manifest](FIRST_SAMPLE_EXACT_BOX_SHA256.txt) · [Replay index](FIRST_SAMPLE_EVIDENCE.md)

## Full first rectangle

Scout replayed the integrated theorem for the entire first rectangle and all 36 sample disks. The proof uses the sampled DFT and Cauchy envelope in the companion package. The numerical proof shards are retained on Scout. This package includes build drivers, verified statements, and receipts. [Integrated report](FIRST_PANEL_SHARED_REPLAY_20261205/REPORT.md) · [DFT bridge](FIRST_PANEL_SAMPLE8_20261205/FirstPanelRecordedBudget.lean)

## Two adjacent rectangles

Write H = 3,000,175,332,800 and L(s) = (1 − 3⁻ˢ)ζ(s). Lean proves ζ(s) ≠ 0 and |1/L(s)| ≤ 100/9 throughout 18/25 ≤ Re(s) ≤ 1 and H − 2 ≤ Im(s) ≤ H − 1. On the lower half alone the widened first-panel theorem gives |1/L(s)| ≤ 5. Scout replayed 401 declarations across 11 target modules with Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The joined theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.

[Joined Lean theorem](NEXT_PANEL_SHARED_REPLAY_20261205/NextPanelIntegratedFinal.lean#L22) · [Widened first panel](NEXT_PANEL_SHARED_REPLAY_20261205/first-extension/FirstPanelWider.lean#L187) · [Scout kernel replay](NEXT_PANEL_SHARED_REPLAY_20261205/replay/SCOUT_JOINED_REPLAY.log) · [Build report](NEXT_PANEL_SHARED_REPLAY_20261205/REPORT.md)

The Lean theorem certifies the two finite rectangles. The associated contour check uses Sage directed intervals together with existing contour inputs. The uniform square-root cancellation estimate remains open. [Sage interval receipt](NEXT_PANEL_SHARED_REPLAY_20261205/JOINED_CUTOFF_SAGE.json) · [Proof Atlas](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/evidence/smoothed-mobius-phase-panels/#joined-panels)
