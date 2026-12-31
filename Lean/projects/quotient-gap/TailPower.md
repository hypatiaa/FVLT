# From the whole spectrum to an additive window

[Lean](TailPower.lean) · [Replay](TailPower.log) · [Exact checks](tail102_check.py) · [Data](tail102.csv)

The target is the full-frequency version in [Matomäki et al., Lemma 3.3(ii), p. 28](https://arxiv.org/pdf/2411.05770v2#page=28). The argument below uses an explicit log-coordinate primitive. It avoids a pointwise inversion at discontinuities.

## Verified on Nucleus

Let $Y=X/H\ge1$. For continuous A suppose the energy $E_j$ on $|t|\le2^jY$ is at most $2^j D$. Define $w(t)=(Y/\max(Y,|t|))^2$. If $P_j$ is the same integral with weight w, then
$$
4^j(P_{j+1}-P_j)\le E_{j+1}-E_j,\qquad
P_j\le 3D-3D/2^j+E_j/4^j.
$$
The first inequality charges only the new half-open annulus. The second follows by induction starting with $P_0=E_0$. Monotone exhaustion proves integrability and
$$
B=\int_{\mathbb R}w(t)|A(t)|^2\,dt\le 3D.
$$
This bound uses only dyadic cutoffs. The synthetic envelope $E_j=2^j$ with each new mass charged at the inner weight approaches 3. This is a property of the envelope calculation, not a claim of sharpness for actual Dirichlet polynomials.

For the clipped product under [LogMean.dyadic](LogMean.lean), TailPower.product gives $R^9 B\le6C(X)$, conditional on the same dyadic Möbius input and scale hypotheses. For each $|s|\le1/Y$, shiftIntegral proves
$$
\int_{\mathbb R}\frac{1+Y^2|e^{ist}-1|^2}{1+t^2}|A(t)|^2\,dt\le 5B .
$$
Lean also checks the log shift, endpoint identity and intermediate-point inequality below. The following integration argument has since been formalized in [Moving.movingWindow](Moving.lean). See the [replay](Moving.log).

## Hand proof of the additive transfer

Let $A(t)=\sum_k a_k k^{-1-it}$ with finitely many real coefficients at positive integers. Group equal products before forming the coefficients. Write $G(x)=\sum_{k\le x}a_k$ and $f(u)=e^{-u}G(e^u)$. This function vanishes sufficiently far to the left and decays exponentially to the right. It belongs to both $L^1$ and $L^2$. Integrating each step from $\log k$ to infinity gives $\widehat f(t)=A(t)/(1+it)$ with transform kernel $e^{-itu}$. Plancherel and the verified multiplier inequality imply, for $h=H/X$ and every $|s|\le h$,
$$
\|f\|_2^2+Y^2\|f(\cdot+s)-f\|_2^2\le K,\qquad K=5B/(2\pi).
$$

For $X\le x\le2X$ put $u=\log x$, $v=\log(x+H)$ and $\delta=v-u\in[0,h]$. A fixed translation alone would not justify using the variable shift. Instead average over $s\in[0,h]$ the inequality
$$
|f(v)-f(u)|^2\le2|f(u+s)-f(u)|^2+2|f(u+s)-f(v)|^2 .
$$
Integrate in x. For the first term $dx=x\,du\le2X\,du$. For the second change $s$ to $r=s-\delta$ **at fixed x**. Enlarge the translated interval to $[-h,h]$ by nonnegativity, then use $dx=(x+H)\,dv\le3X\,dv$. Tonelli and the uniform translation bound give
$$
\int_X^{2X}|f(v)-f(u)|^2 dx\le 2(2X+2\cdot3X)Kh^2=16XKh^2.
$$
Use the exact identity
$$
\frac{G(x+H)-G(x)}{H}=\frac{x+H}{H}(f(v)-f(u))+f(u).
$$
The prefactor is at most $3Y$ and the last term has squared integral at most $2XK$. Squaring with the two-term inequality gives
$$
\frac1X\int_X^{2X}\left|\frac{G(x+H)-G(x)}H\right|^2dx
\le (2\cdot9\cdot16+4)K=292K\le \frac{4380}{2\pi}D.
$$

## Scope

This handles a single product polynomial given the full-frequency hypothesis. It does not recover a low-frequency estimate from a high-frequency-only assumption. The exact rational checks use a synthetic seven-periodic sequence at six window lengths and compare to the pairwise overlap integral. They do not verify Plancherel. The changes of variables, Plancherel application and final integration still need Lean replay. The external dyadic Möbius estimate, correction term and global cancellation remain open here. The annuli are disjoint, while individual arithmetic factors can recur with the costs described in [LogMean](LogMean.md). No principal-window estimate, original bound, RH or GRH is used.
