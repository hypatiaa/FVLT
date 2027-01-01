# Why the white ring wiggles

The white ring chases the green dot in shrinking steps. The wheel order makes the path much more tightly constrained than random ordering of the very same dots.

![White-ring trajectories and centered mean square](comparison.svg)

## Try tick 36

At cutoff 12, pause the [guide](https://hypatiaa.github.io/FVLT/guide.html#rosette) at tick 36. The ring is directly below the gold marker by exactly $1/18$ in mathematical units. At tick 72 it lands on gold.

The moving frequencies in units of $1/72$ turn are $9,8,18,27,16,26$ with coefficients $-1,-1,-1,1,1,1$. Over 36 ticks every even frequency closes. The two odd frequencies belong to 2 and 8. Together they complete four full eight-tick cycles and leave four ticks

$$-\sqrt 2,\quad -2i,\quad +\sqrt 2,\quad 0.$$

The white ring is therefore at $-2-i/18$. At tick 10 the observed mean was $-2.203950-0.256761i$. The green tip is continuous. The ring at time 10.7 still displays tick 10.

## The Brownian comparison

Write $R_j$ for the green dot in mathematical coordinates, $C=M(X)$ for gold, and $A_m$ for white. The [guide's averaging loop](https://github.com/hypatiaa/FVLT/blob/df466b7a1554779a7147401945869e5ced151c0e/guide.html#L668-L677) gives, for $m\ge2$,

$$A_m-A_{m-1}=\frac{R_m-A_{m-1}}{m}.$$

For a bounded cloud this gives a shrinking upper bound on each jump. To compare wandering fairly, take out that division and measure the centered sum $B_m=m(A_m-C)$. Both the wheel path and any shuffle have $B_0=B_Q=0$ over a period of $Q$ ticks.

A uniform permutation of the same green dots preserves the cloud, center, energy and exact return. Let $E=Q^{-1}\sum_j|R_j-C|^2$. Each shuffled centered step has mean square $E$. Two distinct shuffled steps have expected complex product with one conjugated equal to $-E/(Q-1)$ because the centered sum is zero. Thus

$$\mathbb E_{\rm shuffle}|B_m|^2=\frac{m(Q-m)}{Q-1}E.$$

This has the variance shape of a Brownian bridge. The finite shuffle need not have Gaussian steps. No Brownian limit is assumed. For the ring itself, divide either mean square by $m^2$.

For the actual arithmetic sequence, average uniformly over all $Q$ possible starting ticks $r$ for the same number of consecutive samples. Put $B_m(r)=\sum_{j=1}^m(R_{r+j}-C)$. Distinct frequencies are orthogonal under that average. Summing each geometric progression gives exactly

$$\frac1Q\sum_{r=0}^{Q-1}|B_m(r)|^2
=\sum_{d>1}c_d^2\frac{\sin^2(\pi m\alpha_d)}{\sin^2(\pi\alpha_d)}.$$

Here the sum uses only the active wheel primes $p^2\le X$, with $d\le X$ composed of these primes, $q_p$ the largest power of $p$ at most $X$, $Q=\prod q_p$, $c_d=M(\lfloor X/d\rfloor)$ and $\alpha_d=\sum_p v_p(d)/q_p$. Frequencies are distinct modulo one because multiplying a frequency difference by $Q$ and reducing modulo each $q_p$ identifies each exponent modulo $q_p$, and all exponents lie in $[0,q_p)$. Hence $E=\sum_{d>1}c_d^2$.

### Half-cycle mean squares

| Cutoff | Ticks per cycle | Wheel order, all starts | Same points, all permutations |
|---:|---:|---:|---:|
| 9 | 72 | 10.191 | 91.268 |
| 12 | 72 | 8.000 | 109.521 |
| 18 | 144 | 110.456 | 362.517 |
| 25 | 3600 | 115.234 | 18905.251 |
| 30 | 10800 | 95.472 | 56705.250 |

At cutoff 12 the starting tick chosen by the viewer gives $|B_{36}(0)|^2=4$. Averaging over cyclic starts instead gives $\csc^2(\pi/8)+\csc^2(3\pi/8)=8$. The shuffled value is $7776/71$. The comparison uses all orders analytically. Only the upper right drawing uses a single seeded permutation.

## A uniform difference between these motions

For integer $X\ge9$ write $k=\lfloor\log_2 X\rfloor$. Each $q_p>X/p\ge\sqrt X\ge k$. The last inequality follows directly for $9\le X<16$ and by $2^{k/2}\ge k$ for $k\ge4$ (induction from 4). Since $\sum_p v_p(d)\le k$, every moving frequency obeys

$$1/X\le\alpha_d\le k/(k+1)\le 1-1/X.$$

Thus $\sin(\pi\alpha_d)\ge2/X$ by concavity on a half turn and reflection. The wheel mean square above is at most $X^2 E/4$ for **every** window length. At $m=Q/2$ the ratio to the shuffled mean square is at most $X^2(Q-1)/Q^2<X^2/Q$ when $E>0$. For $X\ge25$, the gears for 2, 3 and 5 alone give $Q>X^3/30$. More generally, once any fixed first $r$ primes are included, the ratio is bounded by $(\prod_{j\le r}p_j)X^{2-r}$. This comparison is at half of a rapidly growing clock period. It gives no comparable conclusion for fixed short windows.

The arithmetic return is much tighter than the bridge control on that scale. This is a bound on motion **around** gold. Adding a constant to every green dot leaves every centered measurement unchanged while moving gold by that constant. The calculation cannot constrain the growth of $M(X)$ or certify independent cancellation.

## Reproduction and status

See the [Lean proof map](../RingProof.md) and [replay](../RosAudit.log). The rendered paths and floating-point table are JavaScript checks. No fitted randomness or inference about the Möbius signs. Overlapping windows are diagnostic averages and supply no matching capacity.

Run `node white.cjs path/to/guide.html` using Node 24 and [the pinned guide](https://github.com/hypatiaa/FVLT/blob/df466b7a1554779a7147401945869e5ced151c0e/guide.html). The script checks the normalized source digest, executes the viewer's own arithmetic and SVG positioning code against lightweight DOM stubs, and checks all 14,688 tick averages across the five cutoffs. It verifies the cyclic formula directly at every length for 12 and at each half-cycle otherwise. [Summary](summary.json) includes the all-length mean square, obtained by averaging the sine numerator to 1/2. [Tick data](ticks.csv) include the viewer's actual starting position and both mean-square predictions.
