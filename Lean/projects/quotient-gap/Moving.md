# From spectral energy to a moving interval

[Lean](Moving.lean) · [Kernel replay](Moving.log) · [Preceding frequency estimate](TailPower.md)

For a finite set of positive integers with real coefficients, put $Y=X/H$, $0<H\le X$,
$A(t)=\sum_k (a_k/k)e^{-it\log k}$ and
$B=\int_{\mathbb R}\min(1,Y^2/t^2)|A(t)|^2\,dt$ with unit weight at zero.
Moving.movingWindow proves

$$
\frac{1}{X}\int_X^{2X}\left(\frac{1}{H}\sum_{x<k\le x+H}a_k\right)^2 dx
\le \frac{1460}{2\pi} B.
$$

## Why a moving shift costs a constant

Set $f(u)=e^{-u}\sum_{k\le e^u}a_k$. At cycle frequency $w$ its integral Fourier transform is
$A(2\pi w)/(1+2\pi iw)$. The proof identifies the integral transform almost everywhere with the L² transform, then applies Plancherel to translations. Changing variables to angular frequency accounts for the denominator $2\pi$. The unshifted energy plus $Y^2$ times the squared translation difference for $|s|\le H/X$ fits the common budget $K=5B/(2\pi)$.

The actual shift depends on the starting point. Insert a common intermediate point and average the two squared differences. The two log coordinates use separate Jacobians. Fubini and the fixed-shift estimate give an integrated difference cost at most $16XK$. The window identity and elementary square bounds cost $18\cdot16+4=292$ after normalization. Integrability is proved for the finite input.

## What gets counted

Adjacent half-open cuts add exactly. A site $k$ is active for starts in $[k-H,k)$, of length $H$. Its weight after division by $H$ integrates to one on the line and at most one on any restricted set of starts. Windows overlap. The squared sum retains their signed cross terms. Grouping equal product sites adds the original coefficients and does not give disjointness of their individual factors.

## Remaining arithmetic

Moving.dyadicTransfer bounds the mean by $4380D/(2\pi)$ given cumulative energies at radii $2^j Y$ at most $2^j D$. Moving.product translates the earlier grouped product estimate under its scale, residue-source and saving hypotheses. Neither result assumes RH, GRH, the principal window or the original cancellation estimate. Establishing the arithmetic inputs and controlling the remaining terms uniformly are still open.
