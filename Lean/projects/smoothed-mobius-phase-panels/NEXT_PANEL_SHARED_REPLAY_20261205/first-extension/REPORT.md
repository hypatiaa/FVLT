# Wider left edge for the first phase panel

The rectangle has the same height interval as the first phase panel, with the left edge at \(18/25=0.72\). Write \(H=3{,}000{,}175{,}332{,}800\) and \(L(s)=(1-3^{-s})\zeta(s)\). The Lean statement `firstPhasePanel_wider` covers

\[
  18/25\le\Re s\le1,\qquad H-2\le\Im s\le H-3/2.
\]

It gives \(\zeta(s)\ne0\) and \(|1/L(s)|\le5\). The companion theorem `firstPhasePanel_wider_lower` proves \(|L(s)|\ge1/5\). The only premise is membership in that rectangle.

The proof imports the same 36 certified disks from `PanelIntegratedFinal`. It retains the original center and 0.27 sample radius. The normalized coordinate now has modulus at most \(B=1259/1000\), beyond the unit sample circle and within the analytic radius. For the coefficient ratio \(q=3/8\), the tail and alias terms satisfy

\[
\frac{M(qB)^{36}}{1-qB}
+\frac{M q^{36}}{(1-q^{36})(1-qB)}\le 0.175,
\qquad M=5\cdot10^{10}.
\]

The separate DFT budget scales each damped mode by \((1259/950)^k\) and checks a common integer denominator. It bounds all nonconstant modes together by 0.349. The constant mode is at least 0.7255, leaving a certified margin above 0.2. The first-panel archive remains intact. [Weighted series and geometry](FirstPanelWider.lean) · [Mode budget](FirstPanelWiderBudget.lean)

## Scout replay

Scout compiled the two modules with Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Independent target-module kernel replay checked 56 declarations in `FirstPanelWiderBudget` and 21 in `FirstPanelWider`, using their exported imports. Both public panel theorems use only `propext`, `Classical.choice`, and `Quot.sound`. The receipt records the exact source and object hashes. [Scout replay](SCOUT_WIDER_REPLAY.log)
