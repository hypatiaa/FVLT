# Squarefree interval cancellation at the actual Möbius band

7 December 2026. The clipped Boolean intervals give an exact
decomposition. The part indexed by small cores has a uniform
square-root-scale bound. The absolute sum after exhausting cancellation
within the individual groups is at least \(X^{1-o(1)}\) for every
polynomially bounded wheel. The signed large-core sum remains the
independent estimate. No RH or GRH hypothesis enters.

## The band is an antichain

Write \(I_X=\{q:X/2<q\le X,\ (q,6)=1\}\) and
\(V(X)=\sum_{q\in I_X}\mu(q)\).
If \(q\mid r\) and \(q<r\), then \(r\ge2q>X\) for \(q\in I_X\).
Therefore every nontrivial divisor interval has at least one endpoint
outside the band. The checked interval identity sums all vertices of
such an interval. The actual band selects an antichain of vertices.
[Lean interval identity](https://github.com/hypatiaa/FVLT/blob/8031aeb03383b579b5dda2d9d195e3d7d5f488ce/Lean/projects/ias-toric-fourier-transport/SquarefreeFaces.lean#L202)

For a squarefree wheel \(B\) coprime to six, put
\[
F_B(t)=\sum_{\substack{d\mid B\\d\le t}}\mu(d),\qquad
W_B(t)=F_B(t)-F_B(t/2).
\]
For each squarefree denominator, write \(q=md\) with
\(d=(q,B)\) and \((m,6B)=1\). The integer \(m\) is the core left
after removing the wheel primes. The exact sum over its surviving
vertices is \(\mu(m)W_B(X/m)\), and
\[
V(X)=\sum_{\substack{m\le X\\(m,6B)=1}}\mu(m)W_B(X/m).
\]
This groups the actual Möbius signs, including their sign on the core.
The vanishing of the full interval says \(F_B(t)=0\) for \(t\ge B>1\).
At the moving thresholds the two prefix sums can retain nonzero
values. For instance, a prime \(p\mid B\) yields the exact difference
\(W_B(t)=W_{B/p}(t)-W_{B/p}(t/p)\). The shifted window can overlap
other branches through incomparable divisors.

For \(B=665=5\cdot7\cdot19\), the divisors \(19\) and \(35\) have
opposite rank parity and belong to the same clipped group whenever
\(35m\le X<38m\). They cancel exactly. For \(B=5005\), the part of
\(30030\) coprime to six, successive ranks are separated by a factor
greater than two. Their rank ranges are \(1\), \(5\)–\(13\),
\(35\)–\(143\), \(385\)–\(1001\), and \(5005\). Hence every group at
every cutoff contains a single rank and all its nonzero signs agree.

## The small-core bound is uniform

Let \(k=\omega(B)\). For each core the selected subsets of the \(k\)
wheel primes form an antichain. A random permutation of those primes
has at most one selected subset as an initial segment. Summing the
probabilities of these disjoint events gives
\(\sum_S \binom{k}{|S|}^{-1}\le1\) over the selected subsets. Thus
\[
\sum_{m\le\sqrt X}|\mu(m)W_B(X/m)|
\ \le\ \lfloor\sqrt X\rfloor\binom{k}{\lfloor k/2\rfloor}.
\]
For a wheel chosen at every cutoff with \(B\le X^A\) for fixed \(A>0\),
the elementary bound \(2^{\omega(B)}\ll_\delta B^\delta\) makes this
\(O_{A,\varepsilon}(X^{1/2+\varepsilon})\) uniformly. Prime factorization
of the cutoff itself is unnecessary for this argument. The signed
large-core bound is consequently equivalent to the desired bound for
\(V(X)\) for any such wheel schedule.
[Lean divisor bound](https://github.com/hypatiaa/FVLT/blob/adfb00586e67cda9dc54fec7f189a7b80c6f0b37/Lean/projects/garcia-pair-count/PairHeight.lean#L9)

## The large-core obstruction is nearly linear

For every squarefree \(m\in I_X\) with \((m,B)=1\), the only surviving
divisor of \(B\) is \(d=1\). That group's absolute contribution is one.
Writing \(Q_K(t)=\#\{n\le t:(n,K)=1,\ \mu(n)^2=1\}\) gives
\[
\sum_{m>\sqrt X}|\mu(m)W_B(X/m)|
\ \ge\ Q_{6B}(X)-Q_{6B}(X/2)\qquad(X\ge4).
\]
The García coprime squarefree count has density
\(\rho(6B)=(6/\pi^2)\prod_{p\mid6B}p/(p+1)\) and absolute error
\(O(2^{\omega(6B)}\sqrt X)\) at the band scale. Its main term in the
difference is \(\rho(6B)X/2\). Since
\(\rho(6B)\ge (6/\pi^2)\,2^{-\omega(6B)}\), for \(B\le X^A\) and
\(0<\eta<1/4\) the main term is \(\gg_{A,\eta}X^{1-\eta}\) and the
error is \(O_{A,\eta}(X^{1/2+\eta})\). Thus the absolute mass after
all within-group cancellation is \(\gg_{A,\eta}X^{1-\eta}\) at every
sufficiently large cutoff, uniformly in the choice of wheel. For
a fixed wheel the displayed singleton count is already linear.
[Lean uniform squarefree count](https://github.com/hypatiaa/FVLT/blob/adfb00586e67cda9dc54fec7f189a7b80c6f0b37/Lean/projects/garcia-pair-count/CoprimeSquarefree.lean#L172)

There is a precise signed version of the obstruction. The singleton
groups in this count carry
\(V_B(X)=\sum_{q\in I_X,\,(q,B)=1}\mu(q)\). Multiplicativity gives
\[
V(X)=\sum_{d\mid B}\mu(d)V_B(X/d),\qquad
V_B(X)=\sum_{\substack{h\le X\\p\mid h\Rightarrow p\mid B}}V(X/h).
\]
In the inverse, expanding the sums at each integer \(q\in I_X\)
gives \(\sum_{h\mid q,\ p\mid h\Rightarrow p\mid B}\mu(q/h)\).
Each prime that divides both \(q\) and \(B\) supplies \(1-1=0\).
For the other integers this coefficient is \(\mu(q)\).
For fixed \(B\) and any power exponent \(\sigma>0\), the inverse
loses at most \(\prod_{p\mid B}(1-p^{-\sigma})^{-1}\), a finite
constant. The square-root-scale estimates for the fixed-wheel
singleton sum and the original band are therefore equivalent.
Any successful use of the clipped intervals must explain
cancellation between signed groups.

## Exact checks

The integer checker grouped the actual band at five cutoffs under
three wheel choices. At the peak \(X=73{,}791{,}943\), the support is
\(11{,}215{,}059\), the signed total is \(-2739\), and the square-root
scale is about \(8590.22\).

| Wheel | Groups with both signs | Terms removed by cancellation | Absolute mass after grouping | Small-core signed sum | Large-core signed sum |
| --- | ---: | ---: | ---: | ---: | ---: |
| \(5005\), eligible part of \(30030\) | 0 | 0 | 11,215,059 | −34 | −2,705 |
| \(665\) | 35,053 | 70,106 | 11,144,953 | 0 | −2,739 |
| \(37{,}182{,}145\), prime prefix with \(B\le X\) | 100,858 | 230,082 | 10,984,977 | −4,412 | +1,673 |

For the growing wheel at the peak, the \(5{,}985{,}095\) singleton
cores in the original band sum to \(-14{,}465\). The other cores
contribute \(+11{,}726\), giving \(-2739\) after recombination.
This pinpoints a measured cross-group cancellation. The uniform
lower bound above rules out replacing it with a sum of absolute
group totals. It leaves the uniform signed estimate open.

[Full integer output](check-output.csv) · [NumPy integer checker](check_band.py)
· [40 independent Sage checks on Nucleus](check_small.sage)

## Lean scope and replay

SquarefreeBandClip.lean proves the actual-band divisibility antichain,
the clipped multiplier antichain, the singleton row for a core in the
band, and the exact signed core partition for a squarefree wheel. The
partition reindexes the nonzero terms by their common divisor with the
wheel. The small-core bound, nearly linear absolute lower bound, and
fixed-wheel convolution equivalence are written arguments using the
FVLT–IAS interval recurrence and the García estimates as specified above.

Scout replayed the clipping file on Lean 4.35.0 with Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679 and warnings as errors. The kernel
checker passed. All six axiom rows contain only propext, Classical.choice,
and Quot.sound.
[Clipping source](SquarefreeBandClip.lean) · [Scout replay](SCOUT_REPLAY.log)
