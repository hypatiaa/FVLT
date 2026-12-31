# One length per scale suffices

[Lean source](BlockArc.lean) · [Nucleus replay](BlockArc.log) · [Analytic sources and external justification](AnalyticSources.md)

The formal chain is **FixedMean → TileMean.MajorArc → mean absolute crossing bound**. The first implication removes a maximum over all subwindows and a range of lengths. FixedMean remains an analytic hypothesis. The proof uses no principal window, RH, GRH or original global estimate.

## The missing estimate

Write \(L=\log n\) and
\[
B_r(t,b)=\sum_{t<m\le t+b,\ m\equiv r\bmod 6}\mu(m),
\qquad M_b(t)=|B_1(t,b)|+|B_5(t,b)|.
\]
For all large integers n, find one positive integer b with
\[
4bL^8\le\sqrt n,\qquad \sum_{t=n}^{3n}M_b(t)\le Cnb/L^{16}
\]
for one uniform constant C. The block length may depend on n. It must work before choosing H. A bound on the absolute value of the combined signed sum would lose the relative signs and does not suffice for this argument.

## Checked finite argument

For an interval starting at a with length k, take all shifts j from 0 to b−1. Each change costs at most 2j at the two ends, even if k is shorter than j. Exchange the summations. For every subinterval of the H-window starting at i and either residue,
\[
 b|B_r(a,k)|\le \sum_{t=i}^{i+H-1} M_b(t)+2b^2 .
\]
Declare a start bad when the sum on the right before the endpoint cost exceeds \(Hb/(2L^8)\). For good starts both contributions are at most this threshold because \(H\ge\sqrt n\). Hence every subwindow sum has magnitude at most \(H/L^8\).

For starts from n to 2n each block is counted at most H times. The total charge is at most H times the sum in FixedMean since \(H\le n\). Dividing by the threshold bounds the number of failed starts by \(2Cn/L^8\). Passing to half-open unit cells gives the real exceptional-set estimate. The endpoint 2n is included. The set may change with H.

This is counting overlap in a mean estimate. No matching is constructed and no fresh cancellation credit is assigned to repeated endpoints. The result does not establish a uniform global signed bound.
