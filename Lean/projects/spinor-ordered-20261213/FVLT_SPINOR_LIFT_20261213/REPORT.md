# A squareful destination for the signed Möbius band

13 December 2026. Independent FVLT investigation following the [ordered-window calculation](../FVLT_ORDERED_WINDOWS_20261213/REPORT.md). The spinor and tensor sectors follow Robin Miller’s FVLT kernel v3.5.0 §8.7. The narrow-operator question was motivated by §§19–20 of the supplied OpenAI manuscript. The proofs here use the existing FVLT crystal, incidence and band definitions, with no ERH proof import.

**An extra cofactor coordinate admits a non-scalar, narrow, commuting projection whose output is the original signed band. A square can receive the entire output despite having zero Möbius weight itself.** This is an algebraic projection. It need not be orthogonal or have bounded norm as the number of inputs increases. The uniform square-root estimate remains open.

## Width and cofactor blocks

Set \(B=5005=5\cdot7\cdot11\cdot13\), the four active axes of the coprime-to-six part of the 720720 wheel. Each cofactor label \(m\) has a copy of the sixteen squarefree divisors of \(B\). Use true denominator \(md\) at vertex \(d\) and label \(m\). A block from input \((m,v)\) to output \((n,u)\) is narrow when its nonzero entries have \(mv<2nu\). The constructed projection satisfies the reverse strict inequality \(nu<2mv\) as well.

If the labels share any active vertex, the ratios of all pairs of labels lie strictly between \(1/2\) and \(2\). [CofactorLift.lean](CofactorLift.lean) proves that every such narrow block commuting with the four prime shifts has to be a scalar times the identity on the divisor index. Different blocks may have different scalars. Let \(a_{ij}\) be those scalars, and \(S_j\) the signed contribution of label \(m_j\). The exact recovery error is
\[
 \sum_j \left(1-\sum_i a_{ij}\right)S_j.
\]
A column-conservative transfer has zero error. This does not license dropping a destination because its native sign vanishes.

## How a transfer between different masks escapes that restriction

The existing Boolean incidence matrix is \(Z_{uv}=1_{u\mid v}\). The clip is \(P_m(d)=1_{X/2<md\le X}\), interpreted as a diagonal matrix. Write \(M_m=Z^{-1}P_m Z\). The original source signal is \(F_m=\mu(m)M_m\).

Let \(L_d\) pull a function back along the partial map \(u\mapsto ud\), returning zero when the two vertices share a prime. Take
\[
 A_m=\sum_{d:\,P_m(d)=1}\mu(d)L_d.
\]
For any \(X/2<n\le X\), put all the blocks \(A_m\) in output row \(n\), with the other block rows zero. Every \(L_d\) commutes with every crystal shift. A nonzero block uses \(v=ud\), so its denominator ratio is \(md/n\), strictly between \(1/2\) and 2. At \(m=n\) the only active divisor is 1, hence \(A_n=I\). The resulting row operator squares to itself whenever \(n\) belongs to the finite index set. These are [carrier_comm, carrier_width](Triple.lean) and [project_narrow, project_comm, project_bit](Projection.lean).

The construction uses the actual cutoff and is allowed to vary with \(X\). Its key identity is \(M_m(d,B)=1\) at each active \(d\). Indeed, a larger comparable vertex cannot be in the same dyadic band. Consequently
\[
 (A_mF_m)_{1,B}=\sum_{d:\,P_m(d)=1}\mu(md)=S_m
 \quad\text{if }(m,B)=1.
\]
The existing [squarefree partition](../SQUAREFREE_INTERVAL_BAND_20261207/SquarefreeBandClip.lean) then gives
\[
 \left(\sum_{\substack{1\le m\le X\\(m,6B)=1}} A_m F_m\right)_{1,B}
 =\sum_{\substack{X/2<q\le X\\(q,6)=1}}\mu(q).
\]
[WholeBand.lean](WholeBand.lean) proves this for every natural cutoff. The projection can use \(n=X\) when eligible or any eligible in-band cofactor. At \(X>0\) any unavailable in-band destination can instead be adjoined solely as a readout row. The bit theorem assumes membership of \(n\) in the chosen summation set. The signed-band theorem itself does not require that every cutoff admit a squareful label.

### A worked example at 720720

The source cofactor \(60013\) is prime. The active vertices are 7 and 11. The two denominators \(420091\) and \(660143\) each have weight \(+1\). The target address is \(n=601^2=361201\), inside the band \((360360,720720]\).

- Its original signal is zero. The prime-power probe \(D_{601}(n)\) equals 1.
- The transfer block is \(-L_7-L_{11}\). Its entry from the 7 vertex into the root is \(-1\), excluding a scalar operator.
- With the original signed signal, that block deposits \(+2\). Multiplying this deposit by the destination’s own \(\mu(n)\) would erase it.
- All cofactors together give \(+89\) by the independent integer sieve. Only the individual \(+2\) example and the general formulas are kernel-checked here.

## Where the saving stalls

The theorem [no_single_core_saving](WholeBand.lean) gives the exact identity
\[
 |(A_mF_m)_{1,B}|=\sum_{d:\,P_m(d)=1}|\mu(md)|.
\]
For this fixed wheel every retained vertex of one cofactor has the same rank. A gain must therefore arise between different cofactors. Grouping by identical occupied masks gives a precise intermediate test. With \(D\) the active vertex set,
\[
 L(X)=\sum_{D\ne\varnothing}
 \left|\sum_{d\in D}\mu(d)\right|
 \left|\sum_{m:\ \mathrm{mask}(m)=D}\mu(m)\right|.
\]
All cofactor sums here include the coprimality restriction \((m,30030)=1\). Even the root-only mask already contains exactly the interval \(X/2<m\le X\) with that restriction. [singleton_core](Triple.lean) proves that its summand is \(\mu(m)\).

| X | Unsigned mass | L(X) | Root-only signed sum | V(X) | Floor square root |
|---:|---:|---:|---:|---:|---:|
| 720,720 | 109,533 | 3,837 | −785 | 89 | 848 |
| 5,001,000 | 760,067 | 8,073 | −1,853 | −549 | 2,236 |
| 49,999,903 | 7,599,066 | 16,150 | −2,968 | −620 | 7,071 |
| 73,791,943 | 11,215,059 | 19,697 | −4,626 | −2,739 | 8,590 |

The first failure of \(L(X)\le\sqrt X\) in a scan of 1 through 5,000 is \(X=43\), where the mask budget equals 7. The larger points above are checkpoints. These failures concern the constant-one mask budget. They do not disprove \(O_\varepsilon(X^{1/2+\varepsilon})\). An all-cutoff estimate for the signed superposition of the carriers is still needed. An operator-width bound alone permits arbitrarily many labels to feed one row.

## Reproduce on Nucleus

Run `python -B replay.py` for the isolated Lean run and `python -B census.py` for the independent C++ sieve. Both scripts run in newly allocated scratch directories via SSH. The Lean runner checks the sibling source pins, PhysLib and Mathlib commits, compiles with zero trust and warnings as errors, and runs leanchecker. See [Lean receipt](NUCLEUS_REPLAY.txt), [C++ source](census.cpp), [summary](SUMMARY.tsv), and [individual masks](CELLS.tsv). Mask bit \(i\) is the vertex whose prime subset is encoded by the four bits of \(i\) in order 5, 7, 11, 13. The sieve separately computes the band totals directly and by regrouping, asserting equality before printing. No RH, GRH or independent cancellation hypothesis enters these arguments.
