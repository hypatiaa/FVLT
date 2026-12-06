# Two adjacent phase panels on Scout

**The joint replay passed.** The theorem certifies \(0.72\le\Re s\le1\) from \(H-2\) through \(H-1\), with \(\zeta(s)\ne0\) and \(|1/L(s)|\le100/9\) everywhere in the joined rectangle. The common left edge is \(0.18\) farther left than the original first-panel certificate. The final declarations use only Lean’s standard axioms and have no RH or GRH premise. Scout replayed 401 target declarations across 11 modules in one run. [Final theorem](NextPanelIntegratedFinal.lean#L22) · [Joint replay](replay/SCOUT_JOINED_REPLAY.log)

Let \(H=3{,}000{,}175{,}332{,}800\) and \(L(s)=(1-3^{-s})\zeta(s)\). The next height interval is \(H-3/2\le\Im s\le H-1\), immediately above the first interval \(H-2\le\Im s\le H-3/2\). The next circle keeps the first panel’s radius \(27/100\) and shifts the center from \(19/20+i(H-7/4)\) to \(19/20+i(H-5/4)\). [Panel geometry](NextPhasePanel.lean)

## Left edge

The first panel independently replays with the same 36 sample disks and an enlarged Taylor evaluation region. Its full half-unit rectangle reaches \(\Re s=18/25=0.72\), where the proof gives \(|1/L|\le5\). The original certified rectangle started at \(0.9\). [Lean declaration](first-extension/FirstPanelWider.lean#L187) · [Scout replay](first-extension/SCOUT_WIDER_REPLAY.log)

For the next panel, the weighted Fourier model uses \(|u|\le63/50\) in the sample-scaled coordinate. The checked absolute bound on the nonconstant modes is \(0.44\), the Taylor tail and folded alias error total at most \(0.181\), and the constant mode has modulus at least \(0.72\). All 36 new sample disks were certified to \(5\cdot10^{-6}\). The join selects the appropriate half-unit at \(H-3/2\). [Exact DFT budget](NextPanelRecordedBudget.lean) · [Weighted Taylor bound](NextPanelWide.lean) · [Join](NextPanelJoinedGate.lean)

## Reusing the numerical proof

The 36 new anchors are certified rational shifts of the first set. The next reflection factor, Euler factor, and principal-value targets are generated with Scout’s Sage installation, then used as rational targets in the Lean comparisons. The contour proof reuses all five first-panel contour moments. The analytic contour error is below \(8\cdot10^{-18}\) and all 72 grid values are certified to \(2\cdot10^{-14}\) at the new anchors. [Anchor certificates](NextPanelSampleAnchors.lean) · [Sage target generator](next-panel-reference-sage.py) · [Contour replay](grids/SCOUT_NEXT_GRID_REPLAY.log)

Direct translation of all 46 powers would magnify the original uniform moment errors. For the shifted short sums, the Chebyshev expansion keeps degrees \(0\) through \(22\), so its retained polynomial pairs with the first 23 of the 46 certified moments on each side. The omitted degrees and the moment errors have separate rational budgets. All 72 short sums are within \(10^{-6}\) of the checked rational centers. [Short-sum theorem](shorts/NextPanelShortFinal.lean) · [Chebyshev model and reference generator](shorts/next-panel-cheb-centers.py)

The Lean toolchain is 4.35.0 on Scout with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, as in the first-panel replay. The results concern these finite rectangles. The old Sage walk near \(1/2\) uses a different, narrower height band. [First-panel archive](../FIRST_PANEL_SHARED_REPLAY_20261205/REPORT.md) · [Scope of the earlier Sage walk](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/evidence/smoothed-mobius-phase-panels/#sage)

The joined Lean source matches the replay hash `83561d2030bb957736d620a00268feffec4bff586d6c14132607b78d9a46387c`. The post-replay process check found no Lean workers, uninterruptible processes, or zombies under the Scout account. [Reproduction script](scout-replay.sh) · [Short-sum replay](shorts/replay/NextPanelShortFinal.replay.log)

The twelve Chebyshev budget chunks and their dispatcher match the [source SHA-256 hashes read from Scout](shorts/replay/SCOUT_CHEB_SOURCE_SHA256SUMS). The replay drivers use the compiled imports from the first-panel archive.
