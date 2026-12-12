# One photon, two Boolean cubes, and Robin’s inequality at 720720

Take \(N=720\cdot1001=2^4 3^2 5\cdot7\cdot11\cdot13\). In the one-particle Fock sector the conductor projector tests which Fourier bins are coprime to \(N\). A mode in bin 7 passes the 720 test and fails the 1001 test. Bins 1 and 17 pass both, so a one-photon superposition in those bins keeps both coefficients and their Vernier relative phase. [Two-bin embedding](PhotonFock.lean)

For each prime \(p\), let \(D_p\) be the diagonal indicator of bins divisible by \(p\). The primitive projector multiplies the amplitude by \(\prod_p(1-D_p)\). Two primes give the square \(1-D_p-D_q+D_pD_q\). Adding a third prime gives a cube, with the second square face subtracted. This is the same alternating sign \((-1)^{|S|}=\mu(\prod_{p\in S}p)\) as in the squarefree divisor cube. The two blocks \(\{2,3,5\}\) and \(\{7,11,13\}\) give two cubes whose product is the six-dimensional cube on this shell.

For a uniformly counted bin, the divisibility test for a set of distinct primes with product \(d\mid N\) has count \(N/d\). Thus evaluating the cube products at \(1/p\) gives \(192\) primitive bins on 720, \(720\) on 1001, and \(138{,}240\) on their product. On the 1001 cube the signed counts are \(1001-143-91-77+13+11+7-1=720\). [Exact rational identities](BooleanRobin.lean)

The connection to **Guy Robin’s inequality** uses the same Boolean polynomial with different weights. If \(p^a\parallel N\), the divisor-sum factor is \((1-p^{-(a+1)})/(1-p^{-1})\), from the finite geometric sum. Therefore

\[
\frac{\sigma(N)}{N}
=\frac{N}{\varphi(N)}\prod_{p^a\parallel N}(1-p^{-(a+1)}).
\]

The denominator of each factor comes from the primitive-bin count. The numerator evaluates the same signed cube at the terminal prime-power weights. For 720720 the result is \(248/55\). The existing viewer proof `ViewerRobin.shell720720` uses the certified lower threshold \(296/64\) and proves \(\sigma(N)<e^\gamma N\log\log N\). That proof is in `FOURIER_VIEWER_ROBIN_LEAN_v0_1_20261123/ViewerRobinExamples.lean` in the local workspace, with a separate Lean 4.33.1 replay. [Upstream finite-range Robin theorem](https://github.com/kimihiro64/Robin1984/blob/acab1a31f31e0499518a4416b63281e0b4838f9c/Robin1984/Finite/FiniteComplete.lean)

This closes a fixed-shell connection between the one-photon phase, the primitive CRT selector, the Boolean sign pattern, and the divisor-sum test. The clipped Möbius band depends on which denominators enter at each cutoff. Controlling its signed residue uniformly still requires an arithmetic estimate.

Run `python -B replay.py` against pinned PhysLib on Nucleus. The driver checks the pinned full Fock source hash and rebuilds its unchanged generic polynomial declarations in the same run as the new bridge. The 720720 calculation applies generic projector theorems with exact bin membership proofs. [Nucleus replay](NUCLEUS_REPLAY.txt)
