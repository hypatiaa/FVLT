# The least absolute mass preserving the active Fourier lines

[Lean](TickTriple.lean) · [Nucleus replay](TickTriple.log) · [Exact checks](triple132.py) · [FVLT route](FVLTPath.md)

**Result.** The active complex coefficients and the mean impose an exact minimum absolute mass on the circular array representing the pair sums. For the real parts alone the minimum is obtained by applying the same formula to the even part. Neither estimate is yet bounded uniformly at linear scale.

## Three ticks per address

Start with the full [ranked clock](OrientedClock.md) at N = 6Q, Q a power of two. X carries the actual Möbius signs on occupied ticks. Put M = ∑ X. Take the circular self-convolution Y(t) = ∑ X(s)X(t−s). This accounts for every ordered term once. No endpoint matching or additional physical capacity is inferred. The [four-site cancellation](OrbitSign.md) already cancels inside Y.

The unnormalized transform of Y is Gₖ², where G is the transform of X. The [active nonconstant periods](SuccessiveClock.md) are exactly the divisors 3·2ʲ, equivalently 3 does not divide k. All those coefficients agree between two arrays precisely when their difference has period 2Q. Indeed, translation by 2Q multiplies each frequency by a cube root of unity, equal to one exactly at the multiples of three. Use Fourier inversion for the converse.

Therefore every allowed change subtracts a common number u(t) from the three entries at t, t+2Q, t+4Q for 0 ≤ t < 2Q. The mean is preserved exactly when ∑ u = 0. On the three entries the strip mask H always sums to one. The boundary triple has weights 1/2, 0, 1/2. A common shift preserves the centered strip contribution even there. A mean-preserving shift also preserves W = M² + ∑ HY. These are equivalent real arrays for testing. They need not arise as new arithmetic populations.

## Sharp formula

Sort each triple to obtain a ≤ b ≤ c, keeping its addresses for applying the shift. Write A, B, C for their respective column sums. Then A+B+C = M², so C ≥ 0.

> Minimum absolute mass with fixed mean = |A| + |B| + |C|.

The three triangle inequalities give this lower bound for every shift with sum zero. To attain it, choose shifts between consecutive columns whose sums straddle zero. If A ≥ 0 use min(a,0) and a. For columns f ≤ h with totals F ≤ 0 ≤ H, use u = f + r(h−f), with r = −F/(H−F), taking r = 0 if F = 0. Then each shifted column has one weak sign, so all three inequalities are equalities. Without the mean constraint, subtracting b gives C−A. This can change the target.

For the real parts replace Y by E(t) = (Y(t)+Y(−t))/2. This keeps the mean and the real Fourier coefficients and contracts absolute mass. Every competing array with the correct real parts can likewise be averaged with its reflection. Its even part then has the same active complex coefficients as E. The formula applied to E gives a lower bound, attained by the shifts above. In particular the reflected minimum L yields |W| ≤ M² + L ≤ 2L. A linear bound on L suffices but may be stronger than necessary.

## Direct positivity test

The candidate [GLn crossing step](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/Integrals.lean#L103-L120) starts with a weighted autocorrelation and a separate aggregate estimate. Test only the proposed direct ordinary cyclic autocorrelation analogue. Its transform would have coefficients of the form |Zₖ|², all nonnegative.

At n = 900 the three signed sums of X modulo 3 are (−2,−8,−1). With a,b,c denoting these sums, the line k = N/3 satisfies

> 4 Re(Gₖ²) = (2a−b−c)² − 3(b−c)² = −122.

The line has exact period three. No allowed shift can repair its negative real part. Thus a single ordinary autocorrelation cannot reproduce all active real coefficients here. This does not obstruct a difference of two autocorrelations, a different weighted construction, or a bound on their aggregate. In particular the signed contribution of the whole conductor also depends on its mask weight.

## Exact checks

Raw is the absolute mass of Y. Free drops the mean constraint. Fixed keeps all active complex lines and the mean. Real keeps the active real parts and the mean. The final column is four times the real part at period three.

| n | sites | N | M | W | Raw | Free | Fixed | Real | Third |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|40|9|192|−5|39|77|73|77|57|−8|
|216|47|768|−7|69|1289|975|1009|753|−2|
|900|201|3072|−11|254|12025|8623|8655|5811|−122|
|2000|447|6144|−7|252|38477|27543|27665|19397|358|
|5000|1117|24576|5|−488|191717|137065|137375|98941|−4892|
|10000|2222|49152|8|1346|540770|385321|385754|276788|−6074|
|20000|4452|98304|−38|4796|1535852|1098883|1099070|780094|286|

Lean verifies the phase algebra, centered contrast, median, lower bound and attaining shift for finite sorted triples, and the period-three calculation given the inputs. The Fourier interpretation, reflection argument and normalization are hand deductions. The Python computation checks actual ranks, total W, shifted costs and the period-three line with integer and rational arithmetic. The ratios in the table give no asymptotic conclusion. No original W estimate, principal window, RH or GRH enters.
