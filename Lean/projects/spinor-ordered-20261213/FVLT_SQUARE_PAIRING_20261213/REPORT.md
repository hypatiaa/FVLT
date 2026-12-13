# Pairing signed cofactors at the square

13 December 2026 · Robin Miller's FVLT, following the cofactor lift on the 720720 Boolean crystal.

**Finite result.** A fixed order of four local cancellations leaves at most \(\lfloor\sqrt X\rfloor\) unsigned units at every integer \(144\le X\le500,000,000\). The first two passes alone do so from \(43,114\) through \(500,000,000\). The Lean theorem proves the accounting for any cutoff. Two native computations check the finite ranges. The all-cutoff estimate remains open.

## What cancels at 601²

At \(X=720720\) the destination is \(601^2=361201\) in the band \((360360,720720]\). Its own Möbius value is zero. It receives the signed entries of the source denominators unchanged. A square in the destination does not multiply the transported weights by zero.

The prime \(60013\) and \(60023=193\cdot311\) have opposite signs. They have exactly the same two active divisors on the squarefree wheel \(B=5005\).

| Row | Positive term | Negative term | Net |
|---|---:|---:|---:|
| 7 | 420091 | 420161 | 0 |
| 11 | 660143 | 660253 | 0 |

Both contributions of the first cofactor are thus paid by the second one. This pairing occurred in the actual deterministic run. The [witness](WITNESS.txt) records these two pairs, a digest of all the pairs, and the 89 surviving denominators. The [constructor](witness.py) checks disjointness and exact coverage against the direct band, including all signs. It processes the cofactors in increasing order in each row and cancels the most recent available opposite term. The two matched denominators leave the available pool immediately.

## Ordered pairing

For each \(d\mid B\), start with the row

\[
r_d(X)=\sum_{\substack{X/2<md\le X\\(m,30030)=1}}\mu(md).
\]

Inside a row, cancel opposite signs. Treat each remaining unit as one denominator. Carry the residuals through axes \(p=5,7,11,13\), in that order. For each \(p\nmid d\) with \(d\mid B\), compare the balances \(a,b\) at \(d,pd\). Put
\[
 t=\min(a^+,(-b)^+)-\min(b^+,(-a)^+),\qquad
 (a,b)\longmapsto(a-t,b+t).
\]
This uses no target value or population total. Each pass consists of eight disjoint edges. A core with both \(md\) and \(mpd\) in this band would require a ratio less than 2, so every cross-row match changes the cofactor. The rule uses the projected cube adjacency, not the earlier rank-policy Hall graph.

Let \(U_j\) denote total absolute residual after \(j\) passes. Let \(V\) be the coprime-six Möbius band. [SquarePairing.lean](SquarePairing.lean) proves the following.

- **rows_project** identifies the true signed input with the cofactor projection entry, including at a square.
- **different_core** and **legal** check the cofactor separation and the 32 crystal edges.
- **local_cancel**, **mass_update**, and **account** prove that each match uses two units once and preserves the signed sum, for arbitrary edge lists.
- **sweep_bound** gives \(|V(X)|\le U_4(X)\) and \(U_4+2\,\#\mathrm{pairs}=U_0\). The same accounting applies to any prefix of the list.

The [Nucleus receipt](NUCLEUS_REPLAY.txt) covers 12 modules on Lean 4.36.0, trust zero, warnings as errors, leanchecker, and standard axiom reports. No RH, GRH, or independent cancellation input is used. The large integer computations are separate from the Lean replay.

## Two independent counts

[Sweep](sweep.cpp) uses a prime sieve, adding the new endpoint and removing the old endpoint at each cutoff. It checks the signed total against the direct sum after every change and reconstructs the cofactor rows independently at twelve landmarks. [Prefix check](prefix.cpp) uses divisor inversion on integers coprime to 30030, forms row sums by prefix differences, and implements the pair choice by comparisons. It recomputes all five failure counts and the extrema. The sweep selects the least square in the band whose root is coprime to 30030 when one exists. At \(X=1\) the code counts \(1^2\). At \(2\le X\le288\) there is no eligible square. The first nontrivial one is \(17^2=289\). Every cutoff from 289 through 500,000,000 has a nontrivial eligible square. All 83 four-pass failures occur in the arithmetic controls before 289.

| X | Unsigned inputs | Within rows \(U_0\) | 5 | 7 | 11 | 13 | \(V\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 720720 | 109533 | 3837 | 1155 | 261 | 89 | 89 | 89 |
| 73791943 | 11215059 | 19055 | 4843 | 2739 | 2739 | 2739 | −2739 |
| 259573633 | 39450432 | 26438 | 5240 | 1694 | 1646 | 406 | −406 |
| 500000000 | 75990939 | 32075 | 8759 | 2911 | 575 | 477 | −477 |

At 720720 there are 52,848 within-row pairs and 1,874 additional pairs across the four passes. Row 11 retains 45 positive terms and row 13 retains 44. At the excursion peak the four surviving negative rows are 1, 77, 91 and 143 with magnitudes 2416, 49, 171 and 103.

| Stage | Cutoffs exceeding the unit budget | Last failure |
|---|---:|---:|
| Within rows | 499999953 | 500000000 |
| After 5 | 4366360 | 8875093 |
| After 7 | 17152 | 43113 |
| After 11 | 210 | 1138 |
| After 13 | 83 | 143 |

Across all 9,547,662 excursion cutoffs the first pass already suffices. For the full four passes the peak ratio there is \(2739/\sqrt{73791943}\). Over \(720720\le X\le 500000000\) the largest ratio is \(5431/\sqrt{179914391}\), about 0.405. The algorithm leaves both signs at 69,978,897 cutoffs in the full scan. At \(390347126\), \(V=0\) while \(U_4=1732\). Thus these budgets have a real cost even where the signed total vanishes.

## The arithmetic estimate still needed

A useful point to stop the sweep is after 5 and 7. Group the residuals by \(e\mid143\), so each group contains rows \(e,5e,7e,35e\). Its signed sum is unchanged by those two passes. Stripping the 11 and 13 components gives exactly
\[
 t_e=\mu(e)\,V_{858}(\lfloor X/e\rfloor),\qquad
 V_{858}(Y)=\sum_{\substack{Y/2<k\le Y\\(k,858)=1}}\mu(k).
\]
Indeed the remaining squarefree 5 and 7 parts are unrestricted. Terms with repeated prime factors contribute zero. Write \(G=\sum_{e\mid143}|t_e|\) and \(D\) for the total minority-sign mass left in the four groups. Then \(U_2=G+2D\) exactly. This regrouping is a written derivation. The prefix run checks the grouping numerically. In the scan \(D>0\) at 5,565 cutoffs, with maximum 2. From 720720 onward through the tested maximum it is zero. This is not a sign theorem.

A sufficient independent estimate would bound \(G+2D\) uniformly by \(C_\varepsilon X^{1/2+\varepsilon}\). The \(e=1\) term already contains a growing coprime Möbius band. Width, idempotence and the local pairing identities do not supply that estimate. A direct bound on the four-pass residual could exploit cancellation between these four groups.

## A diagonal obstruction at 70,750,000,000

The [large-cutoff run](SCALE.txt) uses the summatory Möbius recurrence restricted to integers coprime to 30030, grouped by integer quotient. It reproduces five controls and tests ten further points of the form \(1,2,5\) times powers of ten from \(10^9\) through \(10^{12}\). All ten pass. At \(10^{12}\) the masses are \(259106,77518,59646,58800,58800\) and the signed sum is \(-58800\). These are sparse tests.

The same run then searches for a positive \(D\) on a grid spaced by 250 million above 500 million. The first grid hit is \(X=70750000000\). An [independent computation](DIAGONAL.txt) reproduces all 16 rows via ordinary Mertens sums and a sum over 30030-smooth dilations. The first face alone gives

| Rows \(1,5,7,35\) | 1 | 5 | 7 | 35 |
|---|---:|---:|---:|---:|
| After within-row cancellation | −6274 | −5912 | 19345 | −7885 |
| After 5 | −6274 | −5912 | 11460 | 0 |
| After 7 | 0 | −5912 | 5186 | 0 |

Row 7 has only rows 1 and 35 as neighbors within this face. Together they can pay at most \(6274+7885=14159\). At least \(19345-14159=5186\) positive units remain regardless of edge order if matches use only this face's edges and the net row balances. Row 5 is diagonally opposite. The face has net \(-726\), yet its residual mass is \(11098\). This rules out extrapolating \(D=0\) from the exhaustive range. It leaves the square-root budget intact. Across all faces \(G=11391,\ D=5186,\ U_2=21763,\ U_4=20577,\ V=-6307\). The search stops at the first grid hit and makes no claim about the first integer failure.

## Why a fixed wheel alone cannot settle the exponent

Here is a written equivalence for the exponent, separate from the Lean accounting. Define \(V_b\) as above with coprimality modulus \(b\). For a prime \(p\nmid b\), split off the multiples of \(p\). Square multiples contribute zero, so
\[
V_b(X)=V_{bp}(X)-V_{bp}(\lfloor X/p\rfloor),\qquad
V_{bp}(X)=\sum_{j\ge0}V_b(\lfloor X/p^j\rfloor).
\]
The sum terminates since \(V_b(0)=0\). If a bound \(|V_6(Y)|\le C Y^\alpha\) were available for every positive integer \(Y\), with \(\alpha>0\), iterating over the four primes and using \(r_d(X)=\mu(d)V_{30030}(\lfloor X/d\rfloor)\) would give
\[
|V_6(X)|\le U_4(X)\le U_0(X)
\le C X^\alpha\prod_{p\mid5005}\frac{1+p^{-\alpha}}{1-p^{-\alpha}}.
\]
Conversely, any upper bound on \(U_4\) controls \(|V_6|\) directly. Thus at a fixed positive exponent the all-cutoff big-O estimates are equivalent up to constants. This argument supplies no initial bound on \(V_6\). The finite savings concern the actual constants and the explicit disjoint matching.

## Reproduction

Use the sibling pinned FVLT packages in the layout named by [replay.py](replay.py). Run the following from this directory with SSH access to Nucleus. Each proof or C++ build runs in separate scratch. The witness runs from stdin.

```text
python -B replay.py
python -B sweep.py
python -B prefix.py
python -B run_witness.py
python -B scale.py
python -B diagonal.py
```

[Direct sweep](SWEEP.txt) · [Independent prefix computation](PREFIX.txt) · [Disjoint pairs](WITNESS.txt) · [Lean receipt](NUCLEUS_REPLAY.txt)
