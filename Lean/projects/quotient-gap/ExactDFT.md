# Exact additive Fourier route to FixedMean

[Lean](ExactDFT.lean) · [Nucleus replay](ExactDFT.log) · [Earlier logarithmic route](DualBand.md)

This route changes the basis. It bypasses Approx without proving it. The physical blocks and the two residue masks stay unchanged. No principal window, RH, GRH or global bound is assumed.

## Exact finite inequalities

Put \(N=4n\). At position \(x=m-1\) in the cyclic group place \(f(x)=\mu(m)\) when \(n<m\le4n\) and \(m\equiv r\bmod6\), and zero elsewhere. Use the unnormalized forward DFT. Treat residues 1 and 5 separately. Write \(S_b(t)=\sum_{j=0}^{b-1}f(t+j)\). For \(n\le t\le3n\) and \(b\le n\) this is precisely the desired integer sum. The index shift preserves the final site.

With \(z_k=\exp(2\pi i k/N)\) the multiplier is \(\sum_{j<b}z_k^j\). Its magnitude is at most b everywhere and at most \(b/D\) where \(b|z_k-1|>2D\). Define \(E\) as the raw squared Fourier mass on the complementary arc, including zero. Parseval gives

\[
D^2 N\sum_t |S_b(t)|^2 \le b^2(D^2 E + N\sum_x |f(x)|^2).
\]

Set \(D=\log^{16}n\). The remaining hypothesis ArcPower asks for a uniform C and, eventually at each n, a common positive integer \(b\le n\) with \(4b\log^8n\le\sqrt n\) and \(D^2 E\le C N^2\) in both residues. Lean gives a total absolute cost over both residues of at most \(8(C+1)nb/D\). This implies [FixedMean](BlockArc.md), MajorArc and the [crossing mean](TileMean.md). The zero mode is charged to E. The high-frequency step uses no prime distribution theorem.

## What the reverse direction says

For \(4hD\le b\), every phase on the retained arc satisfies \(h|z_k-1|\le1/2\). The shorter multiplier has magnitude at least \(h/2\), by summing the phase displacement bounds. The kernel checks

\[
(h/2)^2 E \le N\sum_t |S_h(t)|^2.
\]

Thus a saving on shorter block mean squares would suffice. The inequality does not provide that saving. The cyclic sum includes starts outside the requested interval, and the physical first-moment bound alone cannot simply be substituted here. This is a mean estimate over overlapping blocks, with multiplicity accounted for by the transform. It gives no endpoint-disjoint matching and no uniform global cancellation theorem.

## Lattice checks

[NumPy script](exact92_check.py) · [CSV](exact92.csv). At n = 900, 3000 and 10000 use b = floor(n^0.45). Check every requested block directly against integer prefix sums, reconstruct the cyclic sums by FFT, and compare the frequency cost to the integer sum of squares. At n=900 the two exact absolute totals are 2535 and 2797. The full cyclic square totals are 8865 and 8745.

At all three sizes the asymptotic threshold retains every mode and the displayed b fails the asymptotic width condition. The separate diagnostic D=2 at n=900 retains 219 of 3600 modes and leaves about 1236.58 and 1153.96 of cyclic squared energy outside. These tests check normalization and splitting only. The FFT columns are numerical. No estimate of ArcPower is inferred.
