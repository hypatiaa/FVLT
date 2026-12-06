# Next-height contour grid certificates

This package reuses the five certified contour moments at $1/2+i(H-7/4)$ from the preceding panel. The next sampling circle is centered at $19/20+i(H-5/4)$ with radius $27/100$. The direct and reflected anchors are less than one unit from the moment center. Their horizontal offsets have magnitude at most $3/4$.

The modulus of the factored exponential depends on the horizontal offset. The central-node logarithm remainder remains at most $6\times10^{-6}$ before multiplying by the offset. These two facts retain the previous five-term error budget while covering the translated circle. [Widened moment estimate](NextPanelGridMoments.lean) · [Grid propagation](NextPanelGridModel.lean)

An independent Sage 10.9 calculation used 240-bit complex balls on the full 1537-node trapezoidal grid with half weights at its two ends. The rounded anchors and grid centers agree exactly with the corresponding fields in the canonical next-panel reference. Lean certifies the disks at those centers. [Sage generator](next-grid-reference-sage.py) · [Sage grid reference](SAGE_NEXT_GRID_REFERENCE.json) · [Canonical reference](../NEXT_PANEL_REFERENCE.json)

The indexed grid disks have radius $2\times10^{-14}$ for both branches. The analytic error from each contour integral to its grid is below $8\times10^{-18}$. [Grid disks](NextPanelGridFinal.lean) · [Analytic residuals](NextPanelGridGeometry.lean)

Scout compiled and independently kernel-replayed all ten new modules. Each indexed result depends only on `propext`, `Classical.choice`, and `Quot.sound`. [Scout transcript](SCOUT_NEXT_GRID_REPLAY.log) · [Replay runner](replay-next-grids.sh) · [SHA-256 manifest](SHA256SUMS)
