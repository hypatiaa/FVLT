# Reopening a pair on the 5–7 Boolean face

Robin Miller's FVLT · Discipline · Nucleus · 13 December 2026

**At \(X=70,750,000,000\) all 5,186 blocked units can be matched along existing crystal edges.** The key choice is to retain the identities of the pairs removed inside each row. The net balances alone hide the needed terms.

## What kind of exchange is possible?

The crystal indexes the 16 divisors of 5005. Row labels below are divisors. Lean vertex 0 means row 1, vertex 1 means row 5, and vertex 2 means row 7. The band is \(X/2<q\le X,\ (q,6)=1\) with weight \(\mu(q)\).

The [prior sweep](../FVLT_SQUARE_PAIRING_20261213/REPORT.md) left \(-5912,+5186\) on rows 5 and 7. Their divisor signs are both −1. A single cofactor would give them the same arithmetic sign. Moreover, a matrix \(A\) commuting with all four raising shifts satisfies \(A_{5,7}=A_{7,5}=0\) in divisor labels. For example, multiplying on the left by the 5 shift picks out row 5 at the root. Multiplying on the right gives zero at column 7 since no 5 edge ends there. This applies separately to every commuting cofactor block.

The [cofactor projection](../FVLT_SPINOR_LIFT_20261213/REPORT.md) can still read all four signed sources at the same tensor-sector destination \(250007^2=62503500049\). That address has zero native Möbius weight. It contributes no supply. Matching takes place among squarefree sources, using a separate combinatorial rule.

## A four-term exchange

Choose \(31,300,000\le t\le31,700,000\), with \(\mu(t)=+1\) and \(t\) coprime to \(30030\cdot1561\cdot1591\cdot1601\cdot1615\). Each of the four source cofactors has exactly one active divisor in this band. The first witness has \(t=31,300,019=29\cdot1,079,311\).

| Source denominator | Row | Weight | First actual denominator |
|---|---:|---:|---:|
| \(7\cdot223t\) | 7 | +1 | 48,859,329,659 |
| \(37\cdot43t\) | 1 | +1 | 49,798,330,229 |
| \(1601t\) | 1 | −1 | 50,111,330,419 |
| \(5\cdot17\cdot19t\) | 5 | −1 | 50,549,530,685 |

Undo the pair \(1591t\leftrightarrow1601t\). Match \(1561t\leftrightarrow1601t\) on the 7 edge and \(1591t\leftrightarrow1615t\) on the 5 edge. This replaces one pair by two disjoint pairs and preserves every integer weight. The two original diagonal denominators are absorbed by separate partners. This is an augmenting path.

The scan found 31,984 eligible values of \(t\) individually. We chose the first 5,186 and checked disjointness across the entire selection. The certificate chooses which representatives to keep when cancelling within rows. The old aggregate computation fixed only counts. This is one realization of those counts, without a claim that every prior within-row pairing contains these precise partners.

## Completing the other faces at this cutoff

| Stage | Unmatched absolute mass | Signed sum |
|---|---:|---:|
| After within-row cancellations | 91,855 | −6,307 |
| After 5 and 7 | 21,763 | −6,307 |
| After 5,186 exchanges through 1 | 11,391 | −6,307 |
| After 11 and 13 | 10,205 | −6,307 |
| After 726 paths through 11–1–5 | 8,753 | −6,307 |
| After 1,223 paths through 11–1–5–65 | 6,307 | −6,307 |

Each interior row along a path supplies a previously matched pair. The final paths reopen 1,949 additional pairs at 1 and 1,223 at 5. All 6,307 survivors are negative and in row 65. The original four-pass method gave 20,577. Any opposite-sign matching leaves at least the magnitude of the signed sum, so this witness attains the optimum for this cutoff. The longer paths use the same crystal edges with a chosen order specific to these balances. No assertion is made about the policy-3 distance graph.

## Verification boundaries

- [DiagonalExchange.lean](DiagonalExchange.lean) and [Lean receipt](NUCLEUS_REPLAY.txt) check the direct-entry obstruction, legal edges, path signs and clipping, the square destination, exact four-term projection at the square, and count arithmetic. The result uses the existing FVLT operators. The finite ledger is checked separately.
- [Native run](NATIVE.txt) uses ordinary Mertens sums and smooth dilations to recompute the signed row counts. [Construction](exchange.py) selects actual denominators with a segmented sieve. [Terms](terms.tsv) lists denominator, row, weight, and final mate (0 means unmatched). [Events](events.tsv) records the ordered pair operations. An open event removes the named old pair.
- [Independent checker](verify.cpp) recomputes each of the 108,571 recorded weights by trial division. It verifies the row sums from an independent restricted divisor recurrence, all 67,848 events, the 8,358 removals, band membership, edge legality, disjointness, and the final 51,132 pairs. [Receipt](VERIFY.txt). All omitted nonzero terms balance within their respective rows by subtraction, so they admit internal pairs. Billions of such pairs are not enumerated.
- No RH, GRH, or independent cancellation hypothesis is used. This construction eliminates a finite routing obstruction. Achieving the lower bound \(|V(X)|\) does not estimate its size. A uniform proof still needs to bound the surviving one-sign mass by \(C_\varepsilon X^{1/2+\varepsilon}\) independently of assuming that bound. The count of eligible common factors at this cutoff gives no such estimate.

## Repeat on Nucleus

Keep the sibling packages at the paths in the scripts. Run each script locally with the Nucleus SSH alias. Each full run uses a fresh remote scratch directory.

~~~text
python -B replay.py
python -B native.py
python -B verify.py
~~~
