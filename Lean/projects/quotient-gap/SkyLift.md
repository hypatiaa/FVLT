# The flat sky, the cusp and the signed product strip

[Lean](SkyLift.lean) · [Kernel replay](SkyLift.log) · [Reproduction](sky116.py) · [Axis](AxisDepth.lean) · [Ordered form](GlobalSlope.md)

## What the viewer preserves

Write $z=\exp(2\pi i\tau)$ and $f(z)=z/2-z^2/4$. Adding one turn to the real part of $\tau$ leaves z unchanged. Near the seam, a fraction just below one represents a small negative turn, while a fraction just above zero represents a small positive turn. The labels 0/1 and 1/1 alone do not imply equal amplitudes or equal and opposite turns.

The exact identity $4(f(z)-f(w))=(z-w)(2-z-w)$ gives injectivity on the open unit disk. Also $\Im f(z)=(1-\Re z)\Im z/2$. The cusp compresses the difference, but preserves the side of the real axis. Opposite multipliers have difference of images z and sum of images $-z^2/2$.

## A signed experiment

Use the actual AxisDepth.mass on a finite active set V. A removed site is absent. Both orders of each pair occur in the original definition. For
$K_{ab}=1+[3n^2<2ab\le4n^2]$, put

$$R_k=\sum_{a,b\in V}\mu(a)\mu(b)K_{ab}\cos(k(x_a+x_b)).$$

The phases x here are in radians. For a rotation z with phase x, the real part of $(2z+4f(z))/3$ is $T(x)=(4\cos x-\cos(2x))/3$. The new combination is a proposed measurement separate from the viewer's own map. It satisfies

$$1-T(x)=\tfrac23(1-\cos x)^2\le x^4/6.$$

For $|V|\le n$ and every pair phase satisfying $(x_a+x_b)^4\le1/n$, the difference between W and $(4R_1-R_2)/3$ has magnitude at most $n/3$. This recovers the zero-axis scale in both directions. A bound for this particular combination still needs independent arithmetic input. With all coefficients positive and weights at least one, the same phase restriction leaves at least $5|V|^2/6$ for n positive. This control tests the geometry alone and does not disprove the Möbius estimate.

Keep the arithmetic sign outside the harmonic operation. If the pair sign is negative and it is encoded only by replacing z with −z before squaring, the second harmonic loses the sign. At squared phase at most 1/4, the correct reading minus that incorrect reading is at least 1/3 per negative pair before multiplying by K.

## Positive height

For $P(z)=\Re((2z+4f(z))/3)$,

$$3(1-P(z))=2(1-\Re z)^2+1-|z|^2.$$

Apply this to each product of two site multipliers. If all radii are at most $r<1$, the sum of these nonnegative right sides is at least $|V|^2(1-r^4)$. A fixed positive height therefore defeats a linear absolute-error budget on populations of positive density. This lower bound is on the cost of the triangle estimate, not on the signed error. The theorem budget spells out two sufficient bounds and proves neither premise.

## Numerical control

The script sets $x_a=n^{-1/4}\log(a/n)/\log 3$ for squarefree sites coprime to six in $(n,\sqrt3 n]$. Each phase lies in $(0,n^{-1/4}/2]$. W and counts are exact integers. Cosines use floating point.

| n | Sites | W | Corrected | Sign squared |
|---:|---:|---:|---:|---:|
|899|201|240|239.99072|−18786.98|
|900|201|254|253.99084|−18784.43|
|901|201|352|351.98741|−18648.64|

The two harmonics form one weight per ordered pair. No disjoint matching is inferred, and no endpoint is spent as a cancellation credit. This is a transfer and diagnostic only. The independent pointwise bound on W remains open. No original bound, principal window, RH or GRH is invoked.
