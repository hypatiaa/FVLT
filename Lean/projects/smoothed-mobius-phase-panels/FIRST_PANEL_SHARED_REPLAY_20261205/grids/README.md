# Shared first-panel contour certificates

The two contour-grid certificates use one set of five moments at the complex center with real part 1/2 and imaginary part 12000701331193/4. Every direct and reflected anchor is within 3/4 of this center. At the 512 central quadrature nodes, the norm of the complex logarithm minus the logarithm of the crossing is at most 6e−6. Factoring the constant-log exponential leaves a fifth-order Taylor remainder. A uniform bound on the anchor strip controls the remaining quadrature nodes.

The four indexed declarations in [PanelGridFinal.lean](PanelGridFinal.lean) give an absolute disk radius of 2e−14 around the independent Sage grid centers and a contour-to-grid residual below 8e−18 for each direct and each reflected anchor. The crossing is 1382017/2. All estimates use unconditional inputs.

The values in [moment-centers.json](moment-centers.json) are rational targets for the Lean enclosures. The generators use high-precision arithmetic to choose centers and exact rational arithmetic to supply the polynomial evaluation equalities. Lean proves all required analytic and finite bounds. [Moment generator](build-moment-blocks.py) · [Point assembly generator](build-grid-points.py) · [Independent Sage reference](../PANEL_ANCHOR_REFERENCE.json)

The Scout replay scripts use one Lean worker. The nonmodular runner accepts explicit module names. The modular runner builds the full closure against the canonical panel anchors and reference centers, then independently kernel-replays each target module. [Compile runner](replay-grids.sh) · [Kernel replay runner](replay-compact-grids.sh)

Scout compiled the modular closure in Lean 4.35.0 and independently kernel-replayed all 36 modules. The four final declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. [Scout transcript](SCOUT_GRID_REPLAY.log) · [SHA-256 manifest](SHA256SUMS)
