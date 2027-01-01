# One product triangle at two scales

[Lean](EdgeShift.lean) · [Nucleus replay](EdgeShift.log) · [Integer tests](edge194.py) · [Nearby frequency argument](NearTone.md) · [Scale estimates](ScaleTone.md)

**Exact identity.** The two sloping boundaries are translates in log scale. The same shift works on the original integer lattice without interpolating the signs. Two signed interval sums squared remain. The shift alone yields no change of growth order.

## The full sum

For any real n>0 set r=√3, q=2/r. Use f(x)=μ(x)1{gcd(x,6)=1} on positive integers. The unnormalized ordered sum W₀(n) on n<x,y≤rn uses f(x)f(y) with weight 1+1{3n²<2xy≤4n²}. Define

    M(n) = sum f(x) for n<x≤rn
    P(n) = sum f(x) for qn<x≤rn
    A(n) = sum f(x)f(y) for x,y>n and xy≤3n²/2
    B(n) = 2M(n)² − P(n)².

Then

    W₀(n) = B(n) + A(qn) − A(n).

Indeed, on the band every pair with either coordinate ≤qn has product ≤2n². Its total over that union is M²−P². For both coordinates >qn the remaining upper cut is exactly A(qn) since 3q²/2=2. Each coordinate there is <2n/q=rn. Both coordinates in the lower cut A(n) are <3n/2≤rn. Subtract that entire cut, including equality, and retain the original M². This proves the formula for every real weight sequence as well. Lean checks the scale relations, support, pointwise kernel, finite sum, abstract telescope and scalar contraction. The specialization to integers and the analysis below are by hand.

## What contracts

Write E=W₀−B. Then

    A(qn)/(qn)² = (3/4)[A(n)/n² + E(n)/n²].
    A(n) = sum over j≥1 of E(n/q^j).

The second sum terminates because below sqrt(2/3) the triangle is empty. For every p>0 on real scales E=O(n^p) iff A=O(n^p), by summing with factor 1/(q^p−1) in one direction and differencing in the other. Bounds at infinity extend to small scales by increasing the constant. For p≥1 integer and real estimates transfer since a scale change of at most one costs O(n) for bounded f. Only O(1) boundary rows or columns change wholesale and each remaining row moves each reciprocal endpoint by O(1).

For the *full* sum the equivalent target is

    A(n) + sum over j≥1 of B(n/q^j) = O(n^p).

The left side is precisely the backwards sum of W₀. Differencing recovers W₀. This is a reformulation. For f=1 all the identities hold while W grows quadratically. No matching, reuse of endpoint capacity or extra independent samples enter the telescope. For a fixed power saving one needs a new arithmetic bound on the joint expression for some 1≤p<2. The linear goal requires p=1.

At the weaker scale of the [ScaleTone hand argument](ScaleTone.md), A inherits its pointwise bound O(n² exp(−0.32220 U(n))), U(n)=(log n)^(3/5)/(log log n)^(1/5). Here are the inputs to this corollary. Integrating the single-coordinate contour there over either fixed interval gives a factor O(1/|s|) on each high box from the endpoint difference divided by s. With its polylogarithmic losses, the same height optimization uses min over x>0 of x+x^(−2/3)=(5/2)(2/3)^(3/5), giving half the stated squared exponent 0.4251584… for a single prefix. Thus B is affordable at 0.32220. The backwards sum preserves this bound since the logarithmic derivative with respect to log n of n² exp(−0.32220 U(n)) tends to 2 and is eventually ≥1. This uses the earlier analytic estimates and supplies no stronger bound for W₀.

## Why nearby tones matter

In the notation of NearTone let a=log(3/2), b=log 2, l=log r, h=log q=b−l=(b−a)/2. For a limiting envelope F and unit boundary phases U,V put

    Q(z) = integral from 0 to a of F(z+u) F(z+a−u) du.
    H(z) = 2U Q(z+h) − (3/2)V Q(z).

Substitute u+h on the upper edge to get H exactly for the leading bracket. Solving backwards gives coefficient 3V/(4U) multiplying Q(z−h). Iterating needs earlier values outside a fixed observation window.

There is no lower bound uniform in unrestricted polynomial degree on that window. Choose real θ with exp(iθ(b−a))=V/U. For F(z)=exp((−1+iθ)z), Q(z)=a exp((−1+iθ)(2z+a)), so H vanishes. This exponential itself lies outside the finite real-frequency limit class. But its Taylor polynomials of degree m−1 lie in the polynomial part of that class and converge uniformly on [0,1+l] with error O(C^m/m!) for fixed θ. Their sup norms on [0,1] tend to one. After normalization H tends uniformly to zero on [0,1] while Q(0) stays away from zero. This tests the need for bounded order in the proposed converse. It does not realize these envelopes by actual zeta zeros or refute a fixed-order compactness argument.

## Exact checks

The script checks 6,000 scale identities and 600 telescopes using rational squared cutoffs with three populations. Selected actual rows follow.

| n | M | P | A(n) | A(qn) | W₀ |
|---:|---:|---:|---:|---:|---:|
|40|−5|−3|9|7|39|
|900|−11|−6|38|86|254|
|2000|−7|0|79|233|252|
|5000|5|4|22|−500|−488|
|65536|−14|10|1422|−917|−2047|
|262144|−64|−136|−6099|7556|3351|
|1048576|−1|144|49036|43580|−26190|

At the last scale the full band has squared sum one, yet B=−20734. Dropping the inner prefix would change the result substantially. Neither RH, GRH, the principal window nor an assumed power saving is used.
