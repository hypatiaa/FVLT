# Polynomial frequency bands — analytic supplement to SixGrid

This is a hand argument using external theorems. [SixGrid.lean](SixGrid.lean) and [its replay](SixGrid.log) cover the finite accounting and grid transfer only.

Fix A > 0. For U sufficiently large, a ≥ U, a < b ≤ 2a and |t| ≤ U^A, each fine slot of either lane satisfies
$$
\left|\sum_{a<n\le b,\ n\equiv c\bmod 7560}\mu(n)n^{-1-it}\right|
\ll_A \exp(-c_A(\log U)^{1/4})
$$
with a positive constant independent of the endpoints. We use active residues c ≡ 1 or 5 modulo 6. Other slots of the marked signal vanish. The fixed modulus matters.

## Analytic inputs and details

Use [Khale, An explicit Vinogradov–Korobov zero-free region for Dirichlet L-functions](https://arxiv.org/pdf/2210.06457), the main zero-free region and the Hurwitz bound (2.4) attributed there to Ford. Use also classical nonvanishing on the line of real part one, Borel–Carathéodory and truncated Perron inversion. At a principal pole use the analytic reciprocal with value zero.

Put q = 7560, d = gcd(c,q), h = q/d. Here d divides 35 and is coprime to h. Write n = dm. Character orthogonality on the units modulo h reduces the slot to averages with unit phases and common factor μ(d)d^(-1-it) of interval sums of μ(m)χ(m) restricted to (m,d)=1, weighted by m^(-1-it). Their unshifted Dirichlet series is
$$
F(s)=L(s,\chi)^{-1}\prod_{p\mid d}(1-\chi(p)p^{-s})^{-1}.
$$
The extra factors are uniformly bounded near the line.

Let l = log a, η = l^(-3/4) and T = exp(l^(1/4)). For |y| ≤ a^A + T and 1−η ≤ σ ≤ 1+1/l we have |F(σ+iy)| ≪_A l^C. Here are details of the reciprocal estimate. For |y| ≥ 10 the disk centered at 1+2η+iy of radius 4η is zero-free for large a, since the available width is at least a constant times l^(-2/3)(log l)^(-1/3). On that disk |L| is polynomial in l by the finite Hurwitz expansion and (2.4) on the left (l η^(3/2) is bounded), and by truncating the Dirichlet series at (|y|+2)^2 with the periodic mean integrated separately on the right. The periodic mean-zero tail is O_h((1+|y|)/(|y|+2)^2) there by partial summation. The Euler product fixes a logarithm at the center of size O(log l). Borel–Carathéodory on radius 3η bounds that logarithm in modulus by O_A(log l). For |y| ≤ 10 use compactness and nonvanishing for the finitely many characters. This does not assume the absence of exceptional real zeros arbitrarily far to the left of the line.

For each endpoint x = floor(a/d)+1/2 or floor(b/d)+1/2, apply truncated Perron to F(1+it+w) x^w/w on Re w = 1/l up to height T. The truncation error is O(l/T) uniformly in t. Outside [x/2,2x] sum the absolute series with the factor 1/T. Inside, sum O(1/(T|m−x|)) using the half-integer cutoff. Shift to Re w = −η. The only residue F(1+it) cancels between the two prefixes. The horizontal sides cost O_A(l^C/T) and the left side costs O_A(l^C exp(−η log x) log(2T/η)). Since x is comparable to a these estimates imply the displayed bound after absorbing polynomial factors.

## Budget and limits

Let M be the sum of absolute fine-slot totals on the interval. There are at most 1260 active slots. The disjoint cell argument bounds the lane magnitude by M. Each practical charge is at most the squared sum of its six slot norms, so the total charge is at most M². The signed fee is at most 2M² by signedCost. Thus any fixed inverse-log amplitude budget V = (log U)^(-B), B > 0, eventually suffices for the signed V² test in this range. Each site enters one fine sum. There is no endpoint matching or independent spending of repeated prefix endpoints.

This gain uses analytic information about μ. It does not follow from the six-slot geometry. It supplies neither arbitrary frequency growth relative to U nor a power saving in U. No original cancellation estimate, principal window, RH or GRH is assumed. The global signed W estimate remains open.
