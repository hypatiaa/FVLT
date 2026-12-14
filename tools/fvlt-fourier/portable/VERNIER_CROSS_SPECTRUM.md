# VernierCrossSpectrum

The tool measures how full Fourier conductor components of a 72-cell
Vernier kernel interact after signed arithmetic weighting and block
aggregation. The complete kernel's conductor components are orthogonal.
Their block contributions can reinforce or oppose one another.

## MCP input

~~~json
{"name":"VernierCrossSpectrum","arguments":{"x":1418,"w":2,"detail":"blocks","limit":4}}
~~~

Use integer cutoffs from 12 through 1,000,000,000. A positive integer
width w starts the blocks at d = 1, 1+w, 1+2w, and so on. The final block
ends at h = floor(sqrt(3x)). Summary mode returns the full run's totals
and matrix. Select detail = rows or blocks to inspect pages of up to
64 records. The zero-based offset selects the first record. Follow
detail.next_offset until it is null. Each detail interval lists its
inclusive endpoints. 

## Arithmetic and Fourier conventions

The reference coefficient is a(n) = μ(n) on factors coprime to six and
zero elsewhere. The tool uses d < e ≤ h and de > h. Each active pair
contributes a(d)a(e) to cell floor(6x/(de)) modulo 72. Positive and
negative counts record the sign of the pair product. The signed count
is their difference.

Write C₆(n) = floor((n+5)/6) + floor((n+1)/6) and
D(n) = C₆(n) − C₆(floor(n/2)). The two cell kernels are
K₂(i) = D(floor(i/3)) − 2D(floor(i/6)) and
K₃(i) = D(floor(i/2)) − 3D(floor(i/6)). K is their sum.
Each kernel uses the full projection

$$
(P_q K)(i) = \frac{1}{72}\sum_{j=0}^{71} c_q(i-j) K(j),
\qquad q\mid 72 .
$$

The returned projection arrays include every cell for all three kernels.
Each array's conductor axis follows the top-level conductors list. Energy
is the sum of squares over the entire 72-cell period. RamanujanSpectrum
independently checks each full energy and reports the energy retained by
the one-dimensional Ramanujan lines. For K, the full energy is 724, the
line energy is 55, and the energy outside those lines is 669.

For each block I, G contains the dot product of its signed cell
populations with each projected kernel. G_K2 and G_K3 retain the two
terms before addition. The tool reports C[q,r] = Σ_I G[I,q]G[I,r] and
checks R_w = tr(C) + 2Σ_{q<r} C[q,r]. Matrix entries and projected values
are exact rational strings. Scalar integers large enough to exceed
JSON's common exact range are decimal strings.

## Signed boundary jumps

For each conductor, let F_d be the coefficient-weighted upper tail of
its projected combined kernel and T_d the upper tail of the coefficient
sequence. The diagonal cell c_d is zero outside de > h. The detail
fields H and Z aggregate the signed jump and diagonal correction,
respectively. The field P_left_minus_right reports the difference of
2T_d F_d − c_d T_d² at the boundaries of the selected interval.
The tool checks the identity 2G = P_left_minus_right − Z − H on every
row, including rows where a(d) is zero, before aggregating it over blocks.
The boundary assigned to row d uses the change from d−1 to d and
includes the strict product cutoff and skipped or wrapped quotient cells.

## Controls and verification

- mobius uses the original signed factors.
- all_positive sets every factor in the original support to +1.
- shuffled reassigns the original signs across the same support. Sort
  factor indices by SHA-256 of the ASCII string seed:n, then by n.
  Read the original signs in that order and assign them to the support
  in ascending order. The default seed is zero.
- chi4_twist multiplies the original coefficients by the primitive
  character modulo 4. It changes the sign on factors congruent to 3
  modulo 4 and preserves the original support.

Use the same x and w for each policy you want to compare. The matrix and
identity checks use exact integer arithmetic. The results verify finite
computations and do not establish the uniform square-root estimate.

