# Whole first phase panel on Scout

**Scout replay passed.** Lean certified all 46 direct and all 46 reflected moments with radius \(10^{-17}\), then proved all 36 sample disks with radius \(10^{-10}\), including the 34 remaining samples. Both integrated declarations replayed with only `propext`, `Classical.choice`, and `Quot.sound`. Neither has an RH or GRH premise. [Integrated Lean theorem](PanelIntegratedFinal.lean#L19) · [Scout receipt](replay/finish-panel.log)

The target is the actual rectangle in `FirstPhasePanel.lean`, with \(0.9\le\Re s\le1\) and \(H-2\le\Im s\le H-3/2\) for \(H=3{,}000{,}175{,}332{,}800\). The final Lean declaration uses the principal character modulo three, \(L(s)=(1-3^{-s})\zeta(s)\), and concludes \(\zeta(s)\ne0\) and \(|1/L(s)|\le10000/5879\) at every point of that rectangle. All numerical inputs are finite and unconditional. [Original rectangle](../FirstPhasePanel.lean)

## Exact analytic reduction

- `PanelSampleAnchors` certifies a rational anchor within \(2\cdot10^{-48}\) of each actual circle point. The unconditional Cauchy bound transfers the computed values to the actual points. It also verifies the Riemann–Siegel decomposition at each anchor. [Anchors and transfer](PanelSampleAnchors.lean)
- `PanelComplexFactors` encloses the Euler factor and the complex reflection factor, including the Stirling and denominator perturbation errors. It proves the full sets of disks at all 36 anchors. [Factor certificates](PanelComplexFactors.lean)
- `PanelBatchAssembly` assembles the true short sums and contour values along with those factor disks. It proves every recorded circle disk from the four indexed numerical inputs. The existing Cauchy coefficient envelope, exact folded DFT, and replayed rational Fourier budget propagate those disks over the rectangle. [Panel assembly](PanelBatchAssembly.lean) · [Fold and budget](../FIRST_PANEL_SAMPLE8_20261205/FirstPanelRecordedBudget.lean)

## Shared numerical work

The two half-plane centers use the same height and therefore the same high phase at each \(n\). At each center the proof uses all 46 normalized moments with radius \(7/25\), scaled by \(((7/25)\log n)^k/k!\). Each complete array is calculated once across \(1\le n\le691008\). The shared offset polynomial then treats all 36 anchors on each side. A geometric factorial tail bound proves that the polynomial error per full short sum is at most \(2\cdot10^{-16}\). [Short-sum truncation](../FIRST_PANEL_SAMPLE8_20261205/FirstPanelSharedMoments.lean)

`PanelMomentEvaluation` uses Gaussian integers to verify all component comparisons between the rational moment polynomial and the reference short-sum centers. `PanelMomentToSums` turns the two arrays of moment disks into the 72 indexed short-sum disks. Sage centers are fixed rational targets for these Lean comparisons. [Evaluation](PanelMomentEvaluation.lean) · [Moment-to-sum transfer](PanelMomentToSums.lean) · [Independent Sage centers](PANEL_MOMENT_REFERENCE.json)

The contour path uses one set of five moments on the 512 central nodes. It factors out the exponential at the crossing so the remaining logarithm is small. The kernel bounds the omitted outer grid nodes and the quadrature error independently at all 72 contour targets. [Grid closure](grids/PanelGridFinal.lean)

The two earlier independent point packages remain reproducible in their original environments. This new package uses separate names for the shared numeric modules and checks all 36 disks together. [Integrated target](PanelIntegratedFinal.lean) · [Scout build and replay script](finish-panel-scout.sh)

## Replay environment

Scout uses Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` from the v36 theorem library. The numerical proof uses kernel-checked arithmetic on the rational certificate data. Sage independently generated the candidate centers. The replay program reads the actual declarations of each named target module and asks Lean’s kernel to check them with the module’s exported imports. The checked shard proof bodies remain on Scout. [Moment build and stage paths](shorts/PANEL_SHORT_MOMENTS_SCOUT.md) · [Replay program](ReplayCompactTarget.lean) · [Contour receipts](grids/SCOUT_GRID_REPLAY.log)

The moment build checked 1,350 shards covering 691,008 rows, then checked 1,349 joins and 184 rational midpoint comparisons. The integrated run independently replayed eight target modules and checked 518 declarations using the exported imports. The integrated source SHA-256 is `fd06c32cae7cb1a4930fcd5cf0596bacacc594957d161d005da40371fd91c492`. [Scout receipt](replay/finish-panel.log)
