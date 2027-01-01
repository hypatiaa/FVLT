# Prime depth and the Fourier diagonal

Use [PrimeBlock](PrimeBlock.md) at one fixed width L. The owner q is the largest prime if it exceeds A=ceil(L/max(1,floor(log₂ L))). Otherwise multiply prime factors in decreasing order until q>L/8. Every supported site is squarefree and coprime to six.

## Exact depth

Suppose distinct sites x<y in one length-L window have the same owner q. Put y−x=qk. For **each** prime p dividing q,

    v_p(y−x)=1,    |y−x|_p = 1/p.

Indeed if q is a large prime p>A then L≤p². For floor(log₂ L)≥4 use K≤2^(K/2) as in PrimeBlock, and for L<16 check A≥√L directly. Thus k<p. Otherwise 0<k<8 and k is even since x,y and q are odd. Only 2,4,6 occur. None contains any owner prime, since p≥5. Squarefreeness gives the result. This is a one-way test on assigned pairs. Merely sharing a residue modulo p does not certify common ownership.

The two sites lie on the same diagonal modulo p and on different residues modulo p². This is an exact finite p-adic distance statement. There is no analytic square-root bound in the valuation alone.

## A square root as an RMS reading

Fix one nonempty owner family in a window, and fix any one prime p dividing that owner. Use the original Fourier pen

    F(s)=Σ_x f(x) exp(π i s x),    v=F(0),    D=Σ_x f(x)².

For this supported family D counts sites. At s=2r/p every point has phase 1. At s=2r/p² the distinct addresses x/p modulo p give

    (1/p) Σ_{r=0}^{p−1} |F(2r/p²)|² = D.

Expand the square. The geometric sum kills every off-diagonal pair exactly by depth one. The root mean square is √D. The r=0 term is v² and can be very different from D. The mean E over the other p−1 readings is also the full primitive p² mean since every nonzero residue modulo p has p lifts among units modulo p². Thus

    v² = pD − (p−1)E,     D−v² = (p−1)(E−D).

This measures enhancement or cancellation within the owner. If q has several prime factors these are alternative exact reconstructions of the same term. Select one per family to compute PrimeBlock's P=Σ_q v_q². Singletons can always use v²=D directly. No endpoints or diagonal budgets are multiplied by the number of primes. The √P used in the exceptional test |S|>4√P is the Euclidean length of the family-sum vector, distinct from the within-family RMS √D and from an estimate on S.

## Exact check and what energy loses

[Python](depth210.py) · [Table](depth210.csv). Run python depth210.py > depth210.csv with NumPy. The script tests the previously located cluster at n=1000000, L=8192 from starts 1175218 through 1175397, retaining the 164 windows with S²>16P. It checks residue separation and evaluates the primitive sum via its exact integer pair kernel. prime_tests counts non-singleton family/prime checks. pairs counts unordered same-owner pairs once per window.

The maximum Q occurs at start 1175313. There are 2489 supported sites, 2310 owners, 201 same-owner pairs, 158 family/prime checks and no depth-two collisions. P=2551, S=−207, Q=1200793344. To test identifiability multiply all signs of each family with negative v by −1. This is a separate synthetic control per window. Every |F(s)| for each individual family is unchanged, even at arbitrary s. Yet P stays 2551 while S becomes 2329 and Q becomes 29339444303904. The control breaks arithmetic compatibility. It proves a loss of orientation in the measurement, not failure of the desired Möbius bound.

[Lean](PrimeDepth.lean) · [Nucleus replay](PrimeDepth.log). Lean checks both nondivisibility arguments given their size and parity inputs, exact divisibility depth, reconstruction algebra and contrast. The assignment, Fourier orthogonality argument, RMS interpretation and numerical checks are separate. No RH, GRH, principal window or cancellation hypothesis. The next test must preserve signed Fourier coefficients or cross-family products to see the orientations.

## Signed conductor-six readout

Run [signed210.py](signed210.py) beside depth210.py. At start 1175313 fold the 8192 sites into residues 1 and 5 modulo 6 **after** summing with their signs. Call the two sums U,V. At s=1/3 the original positive-turn pen gives exactly

    F(1/3) = (U+V)/2 + i √3 (U−V)/2.

These two coordinates recover the two folded sums, not the original sequence. In particular 2 Re F equals S identically on this support and therefore supplies no independent gain. The signed cross-family contribution at zero is S²−P, which uses the relative family orientations. Every ordered cross term is counted as a correlation, never as another matching endpoint.

| Walk | U | V | S | U−V | S²−P | Full folded energy | Line energy |
|---|---:|---:|---:|---:|---:|---:|---:|
| Actual | −97 | −110 | −207 | 13 | 40298 | 21509 | 42849/2 |
| Aligned families | 1159 | 1170 | 2329 | −11 | 5421690 | 2712181 | 5424241/2 |
| Global reversal | 97 | 110 | 207 | −13 | 40298 | 21509 | 42849/2 |

Reproduce the finite FVLT RamanujanSpectrum check with N=6, compute_cuts=false, signal_values=[U,0,0,0,V,0] for each row, indexing from 1. The service reported exact Parseval agreement in each case. Direct calculation gives full folded sum energy U²+V² and line energy (U+V)²/2 by projection onto the constant vector on the two unit residues. The omitted energy (U−V)²/2 measures a contrast but loses its sign. The two controls are synthetic. Flipping every family together negates the coefficient and preserves the energies. Aligning individual families preserves each family's own spectrum while changing the combined spectrum. This calculation uses the exact six-site fold and does not identify its energy with that of the original 8192 sites.
