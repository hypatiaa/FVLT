# Signed products grouped by integer quotient

Let \(D=\lfloor\sqrt X\rfloor\), \(f(a)=\mu(a)\mathbf1_{3\nmid a}\), and \(c_m=\sum_{ab=m,\,a,b\le D}f(a)f(b)\). The exact small-factor identity gives \(Q_D(X)=2V(D)-V(X)\). This replay computes \(Q_D\) from signs up to \(D\). [Small-factor derivation](../SMALL_FACTOR.md)

For \(m>D\), collect \(q=\lfloor X/m\rfloor\). Write \(C_q=\sum c_m\), \(R_q=\sum c_m/m\) on this group, and \(M=(2X/3)(\sum_{a\le D}f(a)/a)^2\). The large-product centered weight in the group is

\[
E_q=\big(q-\lfloor q/3\rfloor\big)C_q-\frac{2X}{3}R_q.
\]

The floor term is exact since \(\lfloor X/(3m)\rfloor=\lfloor q/3\rfloor\). Equivalently, its per-product centered weight is

\[
\frac{(q\bmod3)-1}{3}-\frac23\left(\{X/m\}-\frac12\right).
\]

The residue and fractional terms may have opposite signs or reinforce. The joint target is \(J=M+\sum E_q\). The replay encloses every \(R_q\) using directed integer rounding at scale \(10^{18}\). It reconciles the grouped floor sum against separate quotient blocks for \(X\) and \(X/3\), and it checks 159 small cutoffs by trial-factor Möbius and direct pair enumeration. The narrower intervals for \(J\) in the replay use the exact rational equality \(J=Q_D-\sum_{m\le D}c_m(\lfloor X/m\rfloor-\lfloor X/(3m)\rfloor-2X/(3m))\). The enclosing grouped sum is checked against that value.

## Scout results

Eight sample cutoffs were checked in one nice-priority Python run. The maximum Möbius index was \(31{,}622\), and runtime was 16.88 seconds with peak RSS 32,632 KiB. All comparisons passed. Displayed amounts are rounded from the outward enclosures in the receipt.

| \(X\) | \(D\) | Main \(M\) | Joint \(M+\sum E_q\) | \(\sum|E_q|\) |
|---:|---:|---:|---:|---:|
| 73 | 8 | 1.20 | 3.80 | 2.59 |
| 300,709 | 548 | 9.69 | −223.44 | 1,113.40 |
| 30,922,618 | 5,560 | 45.94 | 1,829.16 | 19,872.21 |
| 68,226,537 | 8,259 | 110.97 | −32.76 | 33,329.87 |
| 73,791,943 | 8,590 | 202.53 | 2,624.11 | 35,442.64 |
| 77,774,198 | 8,818 | 30.30 | −119.24 | 35,575.36 |
| 100,000,000 | 10,000 | 61.61 | −726.50 | 44,046.25 |
| 1,000,000,000 | 31,622 | 1,490.91 | 471.35 | 173,125.46 |

The main plus signed groups stayed within \(D\) at every sample. At the −2,739 peak, \(q=4\)–\(7\) and \(8\)–\(15\) reinforce by +1,009.34 and +839.76, while \(32\)–\(63\) offsets by −724.31. The lower half \(q<4{,}295\) contributes +2,375.24 with absolute group sum 31,435.15, and the upper half contributes +46.34 with absolute group sum 4,007.49. The residue and fractional pieces contribute +905 and +1,516.58. The main reinforces the total correction at this cutoff.

At \(10^9\), the lower half sums to −1,014.80 and the upper half −4.76. The correction has residue contribution −1,352 and fractional contribution +332.44, so its total offsets the positive main. Starting with the main, groups through \(q=7\) reach +2,444.94. Groups \(8\)–\(15\) add −2,628.57, and groups through \(63\) bring the total to −3,222.68 before the remaining groups restore it to +471.35. The exact integer sum is \(Q_D=129\) and \(V(D)=29\), giving \(V(10^9)=-71\) by the small-factor identity.

Taking absolute values after centering each quotient group costs 4.13 times \(D\) at the peak and 5.47 times \(D\) at \(10^9\). The corresponding absolute totals for the uncentered, floor-weighted groups are 113,034,617 and 1,799,385,585. Centering within groups matters before either comparison. The samples do not determine the growth rate of either absolute total.

## Unconditional part and missing estimate

The per-product centered weight has absolute value at most \(2/3\). If \(q\ge\lceil D/2\rceil\), then \(ab\le 2X/D\le 2D+4\). Thus the upper half costs at most \(\tfrac23(2D+4)(1+\log D)\) even before cancellation, by \(\sum_{a\le D}\lfloor(2D+4)/a\rfloor\le(2D+4)(1+\log D)\). The centered \(ab\le D\) contribution also costs \(O(D\log D)\). More generally, the groups with \(q\ge T\) are bounded absolutely by \(\tfrac23(X/T)(1+\log D)\).

The remaining signed estimate is on \(M+\sum_{q<\lceil D/2\rceil} E_q\). The checked examples show both reinforcement and offset between this lower-half sum and the main. They give no uniform bound on the weighted Möbius product counts in those wider quotient intervals. A bound of \(O_\varepsilon(X^{1/2+\varepsilon})\) here would close the remaining estimate in the small-factor reconstruction. This replay and the upper-half estimate use no RH, GRH, or automorphic input.

A weaker sufficient target can keep a factor \(B(D)=\max_{1\le t\le D}|V(t)|/\sqrt t\) on the right. If the lower-half joint sum were bounded by \(C_\varepsilon B(D)X^{1/2+\varepsilon}\) at normalized records, the small-factor identity and the two absolute count bounds would imply \(B(X)\ll_\varepsilon B(\lfloor\sqrt X\rfloor)X^\varepsilon\). This holds by applying the record inequality to a cutoff attaining \(B(X)\). Iteration over the square-root scales sums the exponents to at most \(2\varepsilon\) and adds a power of \(\log X\) from the constants. This would give the desired estimate with arbitrary positive exponent loss. The bound linear in \(B(D)\) remains open.

## Replay

From this directory, with the [pinned Möbius sieve](measure.py) alongside the script, run `python3 -B quotients.py --peak-csv peak-quotients.csv`. The default cutoffs are the eight in the table. The CSV holds every peak group, including exact integer \(C_q\) and floor weights and scaled reciprocal and centered enclosures. [Scout receipt](SCOUT_REPLAY.log) · [Peak quotient data](peak-quotients.csv) · [Hash manifest](SHA256SUMS.txt)
