# From rolling signs to logarithmic modes

[Lean](DualBand.lean) · [Nucleus replay](DualBand.log) · [FixedMean](BlockArc.md) · [Analytic sources](AnalyticSources.md)

For each residue 1 and 5 modulo six take the sign of each length-b Möbius block starting after t, with n ≤ t ≤ 3n and ties assigned +1. Extend this vote by zero elsewhere. The sum of absolute block readings is exactly

\[
\sum_{n<m\le4n,\ m\equiv r\bmod6}\mu(m)w(m),\qquad
w(m)=\sum_{m-b\le t<m} u(t).
\]

Lean indexes this site by x = m−1. The identity collects every incidence once and includes both edges. Each site can occur in multiple blocks, with total absolute coefficient bounded by b. This is an average with overlap explicitly accounted for, not an endpoint-disjoint matching.

## The conditional theorem

Put θ(m) = log(m/n)/2 and L = log n. Use the real cosine and sine of 2πkθ for k from zero through K. In particular the zero mode counts. Joint requires a common admissible b and K at each large n and two estimates.

* Approx asks for every bounded vote sequence an approximation to w of sup error at most b/L¹⁶ with squared coefficient norm at most 2b².
* Power asks for each residue separately that the sum of squares of the raw Möbius readings of these modes be at most C n²/L³².

Lean proves Joint implies FixedMean with constant 2(5+C), hence MajorArc and the conditional crossing mean. The dual weights may depend on the same Möbius data. The earlier [DensityBand](DensityBand.md) estimate combines residues, covers a shorter interval, uses a different frequency spacing and excludes zero. It does not furnish Power as stated.

## One possible scale and the two external steps

Take b = floor(n^0.45), K = floor(n^0.60). Eventually 4bL⁸ ≤ √n. The following arguments are outside the kernel replay.

**Approximation.** Interpolate w at the log coordinates, including zero at m=n and m=4n for large n, and extend by zero to a circle of length one. Neighboring values differ by at most two. Spacing is at least 1/(8n), so the Lipschitz constant is at most 16n. Convolve with the degree K Fejér kernel. Its mass is one and for distance d to the nearest integer its size is at most min(K+1,1/(4(K+1)d²)) by the sine formula. Integrating d times this bound gives error O(n log K/K), eventually smaller than b/L¹⁶. Parseval and the contractive multipliers give squared real coefficient norm at most 2b².

**Consistency check for Power.** Use the [external Theorem 3.1(i)](https://arxiv.org/pdf/2411.05770v2#page=26) with A=32, T=0 and small epsilon below 1/15. On the log circle smear each site uniformly forward by δ=1/(4K). The resulting density has Fourier coefficients equal in magnitude to the original complex readings times |sinc(πkδ)|, where sinc(v)=sin(v)/v. This multiplier is bounded below for k≤K. The smoothed density at y is the signed sum over θ(m) in (y−δ,y] divided by δ. For large n no wrap occurs. In physical coordinates its lower endpoint x=n exp(2(y−δ)) lies between n/2 and 4n wherever the density can be nonzero. Its interval has length at most 16nδ, including any clipping. Apply the progression supremum in a window of length 16nδ on each dyadic base n/2,n,2n. This length is comparable to n^0.40. The exceptional y-length is O(L⁻³²) since dy=dx/(2x). On good y the density is O(n/L³²), and everywhere it is O(n). Thus the integrated square is O(n²/L³²). Parseval gives Power with the constant mode and both real components. This comparison reuses the paper underlying MajorArc. It cannot serve as an independent formal proof of that input.

## Worked lattice

[Script](dual91_check.py) · [CSV](dual91.csv). The block sums and dual pairings agree in integer arithmetic in all six cases. At n=900 the two readings are 2535 and 2797, and the zero modes are −13 and −11. The script approximates continuous Fejér coefficients by a sampled FFT and evaluates the polynomial at the actual site phases. At this cutoff the pairings are only about 900 and 862. The maximum error divided by b exceeds one in both cases. The finite examples do not satisfy the desired approximation accuracy and give no asymptotic certificate. The stated eventual scale is far beyond these tests.

The global refreshed bound remains open. Neither the dual pairing nor the power estimate alone establishes signed compensation across successive conductors.
