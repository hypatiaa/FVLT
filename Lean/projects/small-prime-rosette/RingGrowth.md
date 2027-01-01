# The halfway arrow and Mertens growth

[Lean](RingGrowth.lean) · [Nucleus replay](RingGrowth.log) · [Replay script](replay-growth.sh) · [Earlier clock analysis](RingProof.md)

At cutoff $X$, let $Q$ be the product of the small-prime wheels. Write $V_X(m)$ for the mean over cyclic starts of the squared norm of the centered **sum** of $m$ ticks. The displayed running average divides this power by $m^2$ for positive $m$. Define

$$H_X=V_X(Q/2), \qquad U_X=Q^{-1}\sum_{m=0}^{Q-1} V_X(m).$$

Lean proves that each of the following implies both others.

* For every $\epsilon>0$, $H_X=O_\epsilon(X^{3+\epsilon})$.
* For every $\epsilon>0$, $U_X=O_\epsilon(X^{3+\epsilon})$.
* For every $\delta>0$, $|M(n)|=O_\delta(n^{1/2+\delta})$.

The first two statements start at integer $X=9$, the third at $n=1$. **All three estimates remain open.** The equivalences use no RH, GRH or principal-window input.

## Why doubling matters

At $X=2n$ with $n\ge5$, the $d=2$ term has coefficient $M(n)$. Its wheel size $q_2$ is the largest power of two at most $2n$, so $q_2>n$. Every other wheel is odd. The frequency index $Q/q_2$ is therefore odd and the halfway numerator is exactly one after squaring. Keeping this single nonnegative term in [spectral_sine](RingBound.lean) and [all_lengths](RingTotals.lean) gives

$$n^2 |M(n)|^2\le \pi^2 H_{2n},\qquad n^2 |M(n)|^2\le 2\pi^2 U_{2n}.$$

Use $\epsilon=2\delta$ and absorb four small cutoffs. Conversely the [frequency gap](WheelGap.lean) yields the uniform window cap $X^2 E_X/4$. Under the third estimate with $\delta=\epsilon/2$, the moving energy satisfies

$$E_X\le C_\delta^2 X^{1+\epsilon}\sum_{d\ge2}d^{-1-\epsilon}.$$

The convergent series pays for all supported terms. The cap holds for each length and survives averaging. Overlapping windows confer no endpoint capacity.

The ratio to a random permutation without replacement cancels the moving energy. That relative result gives no absolute growth bound. The [conditional RH implication](RosIntegral.lean) still requires CenterGrowth. The separate [paired zero criterion](RosEta.lean) detects any zero in the open strip, including a hypothetical off-line one.

The replay used Lean 4.35.0 on Nucleus with the Mathlib revision in the first log line. Run bash replay-growth.sh with the matching Mathlib packages on LEAN_PATH. The script checks all twelve modules and prints the axioms for the three equivalences.
