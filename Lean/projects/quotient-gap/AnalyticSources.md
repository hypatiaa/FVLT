# Analytic sources for the FVLT upper crossing

## Read these three places first

Kaisa Matomäki, Maksym Radziwiłł, Xuancheng Shao, Terence Tao and Joni Teräväinen, *Higher uniformity of arithmetic functions in short intervals II. Almost all intervals*. [arXiv:2411.05770v2](https://arxiv.org/abs/2411.05770v2), revised 23 January 2026. Page links below use that version.

1. [Equation (1.4), page 3](https://arxiv.org/pdf/2411.05770v2#page=3). The star takes the supremum over arithmetic progressions inside the interval. A slice of a shorter window in one residue class modulo six qualifies. An empty slice has sum zero.
2. [Theorem 3.1(i), page 26](https://arxiv.org/pdf/2411.05770v2#page=26). Use the first inequality for the Möbius function. It bounds all the progressions at a good start simultaneously. The exceptional set is measured in the real start variable.
3. [Section 3.4, pages 34–37](https://arxiv.org/pdf/2411.05770v2#page=34). Follow the small-frequency proof with \(T=0\), \(f=\mu\), and the unweighted case. [Equations (3.30) and (3.31), page 36](https://arxiv.org/pdf/2411.05770v2#page=36) separate the comparison of lengths from the approximant. For Möbius the approximant vanishes. The separate large-frequency argument begins on page 37.

## How the paper specializes to Lean

[TileMean.MajorArc, lines 246–251](https://github.com/hypatiaa/FVLT/blob/8cf8c66f894b447de6db5b8fec3d20d41816050d/Lean/projects/quotient-gap/TileMean.lean#L246-L251) records the external input. The paper supplies the mathematical justification. A Lean proof of this premise is still required for an unconditional kernel-checked result.

| Paper parameter | FVLT choice | Reason |
|---|---|---|
| \(X\) | positive integer \(n\) sufficiently large | Our scale |
| \(\theta,\varepsilon\) | \(1/3\) and a small fixed \(0<\varepsilon<1/6\) | Every \(\sqrt n\le H\le n\) qualifies |
| \(T\) | 0 | The multiplicative phase is one |
| \(A\) | 8 | Both exceptional length and local cancellation gain eight powers of log |
| Progression | \(z<m\le z+k,\ m\equiv1\) or \(5\bmod6\) | These classes contain the integers coprime to six |
| \(H\) in the viewer application | \(6h\) | Two windows of width \(h\) starting five widths apart fit inside |

For every eligible \(H\), choose a measurable exceptional set \(E_{n,H}\subset[n,2n]\) of length at most \(C n/\log^8 n\). Outside it each indicated sum is bounded by \(H/\log^8 n\). One constant works uniformly. The set may depend on the length. The paper's exponent controlling the allowed size of \(T\) is distinct from the exceptional-set constant in Lean.

[The formal transfer](https://github.com/hypatiaa/FVLT/blob/8cf8c66f894b447de6db5b8fec3d20d41816050d/Lean/projects/quotient-gap/TileMean.md) includes both reciprocal starts and integrates over exceptional centers. With \(L=\log n\) the resulting bound is
\[
\frac{720h^2}{L^{16}}+\frac{4000C h^2}{L^8}
\le 81(720+4000C)\frac n{L^4}.
\]
This controls the mean absolute cost of a one-way crossing. A sum over selected disjoint crossings still requires a separate argument.

## Supporting literature and scope

- [Part II, Figure 2 and Section 3.1, page 27](https://arxiv.org/pdf/2411.05770v2#page=27) map the proof dependencies. [Type II, page 29](https://arxiv.org/pdf/2411.05770v2#page=29) and [Type I, page 32](https://arxiv.org/pdf/2411.05770v2#page=32) are the places to look for the Dirichlet-polynomial estimates.
- Kaisa Matomäki, Xuancheng Shao, Terence Tao and Joni Teräväinen, [*Higher uniformity of arithmetic functions in short intervals I. All intervals*](https://arxiv.org/abs/2204.03754), Forum of Mathematics, Pi 11 (2023), e29. Part II cites this as reference 29 and uses its Theorem 3.1 during the small-frequency argument on [page 35](https://arxiv.org/pdf/2411.05770v2#page=35). The two papers have different Theorems 3.1.
- Kaisa Matomäki and Maksym Radziwiłł, [*Multiplicative functions in short intervals*](https://arxiv.org/abs/1501.04585), Annals of Mathematics 183 (2016). Useful background for the short-to-long average comparison. Qualitative cancellation by itself does not supply the two logarithmic savings above.
- [Part II, equation (1.1), page 2](https://arxiv.org/pdf/2411.05770v2#page=2) defines the prime approximant used separately in [PrimeTwist](https://github.com/hypatiaa/FVLT/blob/585f06294950c8081e84131b9eb3e32dc5914463/Lean/projects/quotient-gap/PrimeTwist.md). The mean bound uses only the Möbius inequality.

## Alternative route through one block length

[BlockArc](BlockArc.md) proves in Lean that a fixed-length mean bound, called FixedMean, suffices for MajorArc. It removes the need to formalize the starred maximum directly.

Here is the external hand deduction of FixedMean. Take \(b=\lfloor n^{2/5}\rfloor\). Eventually \(4b\log^8 n\le\sqrt n\). Apply [Theorem 3.1(i), page 26](https://arxiv.org/pdf/2411.05770v2#page=26) at \(X=n\) and \(X=2n\), each with \(H=b,\ T=0,\ A=16\) and \(0<\varepsilon<1/15\). The strict exponent margin absorbs the factor 2 and rounding. These ranges cover starts from \(n\) to \(3n+1\). For integer block length the two residue sums are constant on each half-open unit cell. Integrate their absolute values over those cells. On good starts their sum is at most \(2b/\log^{16}n\). The exceptional length is \(O(n/\log^{16}n)\) and the trivial cost there is \(2b\). The total is \(O(nb/\log^{16}n)\).

This use of the paper checks that the new input has the right scale. Citing the same theorem here would not independently prove the missing analytic step in Lean. The alternative now needs a first-moment estimate on just one length, with both residues kept separate.

## Verification record

[Lean source](https://github.com/hypatiaa/FVLT/blob/8cf8c66f894b447de6db5b8fec3d20d41816050d/Lean/projects/quotient-gap/TileMean.lean) · [Nucleus replay](https://github.com/hypatiaa/FVLT/blob/8cf8c66f894b447de6db5b8fec3d20d41816050d/Lean/projects/quotient-gap/TileMean.log) · [Atlas revision](https://github.com/hypatiaa/arithmetic-fourier-rh/commit/2d881f1d3891dbe5b5cd69e9959bdad45a3321c4)

The distinction to keep in view is between a published analytic estimate, its specialization to our notation, and a kernel proof of that specialization. The cited replay verifies the conditional implication. Neither RH, GRH nor a principal-window estimate appears in that implication.
