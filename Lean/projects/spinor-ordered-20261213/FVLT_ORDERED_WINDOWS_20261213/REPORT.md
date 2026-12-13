# The signed FVLT band in ordered displacement windows

Independent Lean investigation, December 13, 2026. Robin Miller's FVLT kernel v3.5.0 §8.7, Def. 8.35 and Props. 8.36–37, and the existing [clipped crystal](https://github.com/hypatiaa/FVLT/blob/68a83500a889d3eb50983e4afe15919fac8a4f9e/Lean/projects/boolean-band-720720/REPORT.md) supply the arithmetic. The attached OpenAI manuscript *The extended Riemann hypothesis for Dedekind zeta functions*, printed pp. 44–66 and 124–141, supplies the methods studied here. PDF SHA-256 is 95af7eae4661b66b4a4b2e21ca84f96dcb7558a5cde6b7ef7611898bea903ac1. No paper proof module is imported.

## The transfer that works

FVLT distinguishes the squarefree spinor sector from the repeated-prime tensor sector. On the first, the Möbius sign records the parity of the total degree. On the second, the direct Möbius weight vanishes. The paper's squarefree variables label occurrences. Distinct occurrences of the same letter can both survive. Only when prime slots are distinct does the signed subset rule immediately represent the divisor cube.

For the coprime-to-six part of 720720, use the sixteen squarefree divisors of \(B=5005\). The four crystal steps commute and a second application of any one color is undefined. As zero-extended shift operators, they square to zero. Lemma 19.3 instead requires a bit \(M^2=M\). The actual clipping predicate supplies that bit.

For a cofactor \(m\) and cutoff \(X\), put \(P_{dd}=1_{X/2<md\le X}\), \(Z_{de}=1_{d\mid e}\), and \(M=Z^{-1}PZ\). The incidence inverse has entries \(\mu(d)\mu(e)\) on comparable pairs. Then \(M^2=M\), and for \(\gcd(m,5005)=1\),

\[
 S_m(X)=\sum_{\substack{d\mid5005\\X/2<md\le X}}\mu(md)
 =\mu(m)\, M_{1,5005}.
\]

Here and below matrix subscripts denote divisors. Lean indexes these two vertices by 0 and 15. To reconstruct the original coprime-six band, restrict also to \(\gcd(m,6)=1\). Squareful inputs contribute zero. The Lean statement is per cofactor.

[Band.lean](Band.lean) checks the incidence identity, bit, and exact signed entry. [Ordered.lean](Ordered.lean) proves the \(k=2\) noncommutative bit identity from §19 and implements the fast inverse recursion through three slots. At threshold \(\log b\), the fast block at order \(n\) has input/output ratio at least \(b^n\). In the pullback convention the time of cell \(d\) is \(-\log d\). All tests use exact integers.

For every integer \(2\le b\le17\), the end-to-end block clears both thresholds and

\[
 M_{1,5005}=[W_2(6M-3I)]_{1,5005}+2[W_3]_{1,5005}.
\]

The first-order term has vanished. This is the actual signed core after multiplying both sides by \(\mu(m)\).

## Why cancellation stalls

[Dyadic.lean](Dyadic.lean) checks a stronger obstruction at \(b=2\). Every strict divisibility step has ratio at least 5. Consequently the slow parts through degree two equal \(P\). The third raw coefficient before fast projection equals \(M\). Hence **the two surviving terms, in order, are \(3S_m\) and \(-2S_m\)** including the cofactor sign. This holds for every cutoff and eligible cofactor. Separating their absolute values costs \(5|S_m|\). Summing each term over cofactors reproduces the same proportionality.

At \(X=720720,\ m=60013\), only \(7m\) and \(11m\) survive. Both have weight \(+1\). The two terms are \(6\) and \(-4\), leaving \(2\). Across all cores the [previous arithmetic census](https://github.com/hypatiaa/FVLT/blob/68a83500a889d3eb50983e4afe15919fac8a4f9e/Lean/projects/boolean-band-720720/REPORT.md) gives 89, hence the corresponding totals are 267 and −178.

[Pad.lean](Pad.lean) tests the small-displacement idea of §20.7 against the actual prime shifts. Suppose an integer matrix commutes with **each** crystal shift. Knowing its row at 1 determines every row, by induction along the color edges. If it vanishes at every block with input/output ratio at least 5, the first row is supported only at 1. The operator is then scalar. This rules out a nontrivial narrow operator under these specific commutation and space restrictions. The manuscript uses extra labels and a different space. Its pad theorem has not been assumed or refuted.

The [integer census](census.py) partitions \(X/m\) at all \(d,2d\) for \(d\mid5005\). The left endpoints suffice since the test is \(d\le X/m<2d\). There are 27 distinct nonempty masks. [Results](CENSUS.txt) give the number for which separating absolute values loses mass and counts for two specific signed decompositions. The threshold sweep covers integers 2 through 17 only. It is supplementary to the all-cutoff Lean result at 2.

## What the Vernier can gain

[Probes.lean](Probes.lean) checks finite ingredients from §§7–9. Adding degrees from two positive copies of one prime lands in the tensor sector. A genuine prime-field signal satisfies Frobenius after a formal split recombines, even though the indeterminate by itself is not fixed. Applying the fifth power to 2 modulo 35 gives 32, so one cannot use that prime-field rule indiscriminately on the full wheel.

The Artin–Hasse product on p. 66 suggests a second measurement. Extracting the coefficient at \(T^n\) of its formal logarithmic derivative multiplied by \(T\) gives

\[
 D_p(n)=\sum_{d\mid n,\ p\nmid d}\mu(d).
\]

The finite coefficient identity proved in Lean is \(D_p(p^a m)=1_{m=1}\) for \(m>0,\ p\nmid m\). Thus \(D_5(25)=1\) even though \(\mu(25)=0\). The equal-turn wheels \(5/35=1/7\) have \(D_7(35)=0\) and \(D_7(7)=1\). This uses the original integer as an extra input. It cannot recover hidden scale from phase alone. It detects pure prime powers, without determining their exponent from the bit alone.

## Remaining question

Can we retain a second coordinate, such as the cofactor or prime-power data, on which a narrow operator acts nontrivially, and then project back with the same signed weights and a controlled aggregate cost? Merely tensoring with an unused label cannot improve the sum. A successful argument must couple different cores and bound the total cost of recovering the observable. The independent uniform square-root estimate is open.

This is a partial transfer. It does not formalize the paper's full ordered factorization, general one-slot lemma, high-digit circuit, pressure inequalities, or ERH proof. No RH, GRH, or independent cancellation assumption enters the finite calculations.

## Reproduction

Run `python -B replay.py` in this folder with the pinned sibling Boolean package and SSH access to Nucleus. The runner checks PhysLib and Mathlib commits, transfers source to a fresh temporary folder, invokes Lean with trust zero and warnings as errors, then runs leanchecker on each module. [Replay and axiom output](NUCLEUS_REPLAY.txt). Run `python -B census.py` for the auxiliary exact integer sweep.
