# Four cube-root cutoffs and two whole populations

[Lean algebra](Tooth.lean) · [Nucleus replay](Tooth.log) · [Integer test](tooth188.py) · [Cube threshold](CubeCut.md) · [Signed return](SignedReturn.md)

**Hand result.** There is a deterministic partition of the actual eligible sites into two disjoint sets with signed totals differing by at most one. Each self-form is eventually negative of order n²/log⁶ n and the mixed form is positive of that order. Every endpoint keeps its original Möbius sign. A fixed power saving on the full form cannot be obtained by requiring separate power savings on these three terms. Their signed remainder is still open.

## A moving cutoff with genuine signs

Let r=√3, L=log n, I=(n,rn], f(j)=μ(j)1{(j,6)=1}, K(x,y)=1+1{3n²<2xy≤4n²}, and B the unnormalized ordered sum with kernel K. Thus W₀=B(f,f). Let F_h be f restricted to sites with least prime above y=exp((L+h)/3), 0≤h≤log r. Put v=log(x/n), T=L+v and a=(L+h)/3.

On every subinterval of I the sum of F_h equals the integral against dx of the following density, with error O_A(n/L^A) for each fixed A:

    [-1 + log((T−a)/a)]/T
    − (1/6) ∫_{s,t≥a, s+t≤T−a} ds dt / [s t (T−s−t)].

The region is empty when T<3a. There are only prime, semiprime and three-prime terms. All factors exceed n^(1/3). Replace the ordered prime counts by dt/log t one coordinate at a time using the [unconditional prime number theorem error](https://arxiv.org/abs/2204.01980). With other factors of product m fixed, the inner interval error is O_A(n/(m L^A)) since endpoints are at least n^(1/3) whenever the interval is nonempty. Summing reciprocal factors costs at most O(L²) for either counting or continuous measures, absorbed by increasing A. Removing repeated primes costs O(√n + n∑_{j>n^(1/3)} j^(−2)) = O(n^(2/3)). Divide by the factorials. Changing to product x and the logarithms of the other factors gives the integral. The two-prime density is half the integral of 1/[s(T−s)] from a to T−a.

## A localized response

Choose d=3 log(101/100), and set

    U_h = F_h − 3F_(h+d) + 3F_(h+2d) − F_(h+3d).

Use h=0 and h=3 log(115/100). Each h+3d lies below log r. Pointwise the coefficients multiplying f on the three consecutive least-prime ranges are 1,−2,1 and vanish elsewhere. The two sets of ranges are disjoint.

The prime term drops out. In the two-prime expression expand log(1+(3v−h)/(2L))−log(1+h/L) through degree two. All terms through that degree vanish by the third difference, leaving O(L^(−4)) after division by T. In the three-prime integral the triangle has area (v−h)₊²/2, where z₊=max(z,0). All three logs are L/3+O(1) there, so the density of U_h is

    −9/(4L³) D(v−h) + O(L^(−4)),
    D(t) = t₊² − 3(t−d)₊² + 3(t−2d)₊² − (t−3d)₊².

D vanishes outside [0,3d] and is strictly positive in the interior. The integral approximation localizes the leading density only, not the finite support of U_h. Write U,V for the two responses in increasing order, and a₁,a₂ for their exact signed masses. Each aᵢ is asymptotic to a strictly negative constant times n/L³.

## Cancel the constant before using the strip

For scaled x the leading density intervals are [1,1.01⁹] and [1.15³,1.15³·1.01⁹]. Products within either interval miss the strip. Every product across them is strictly inside. Thus

    B(U,U)=a₁²+O(n²/L⁷),   B(V,V)=a₂²+O(n²/L⁷),
    B(U,V)=2a₁a₂+O(n²/L⁷).

First insert the full integral densities into both coordinates, using two intervals per row. This costs O_A(n²/L^A) for any fixed A since the weights and densities are bounded. Only then replace the densities by their leading terms. Multiplying errors of order L^(−4) by densities of order L^(−3) gives the claimed order. An early absolute bound on the other coordinate would be too large.

Let m=max(|a₁|,|a₂|). For m>0 put Z=(a₂ U−a₁ V)/m, otherwise take Z=0. Then ∑Z=0 exactly, |Z|≤2|f| by disjoint ranges, and

    B(Z,Z)=−2 min(a₁²,a₂²)+O(n²/L⁷).

The constant part vanishes exactly. No fixed power saving is possible on this measurement, despite cancellation of all polynomial terms of degree at most two in the cutoff expansion of the two-prime part.

## Turn the response into disjoint whole sites

First split f fractionally into X=f/2+Z/4 and Y=f/2−Z/4. Each share is nonnegative relative to f, and the shares sum to one at every site. Let W=B(f,f), M=B(f,Z), Q=B(Z,Z). Then

    B(X,X)=W/4+M/4+Q/16,     B(Y,Y)=W/4−M/4+Q/16,
    B(X,Y)=W/4−Q/16.

The [unconditional Mertens estimate](https://arxiv.org/abs/2208.06141), applied as in [SignedReturn](SignedReturn.md), gives |W|+|M| ≪ n² exp(−c L^(3/5)/(log L)^(1/5)) for some c>0 by summing the full f row first. This uses no fixed saving. Thus the Q terms dominate.

Walk in increasing integer order. For each sign separately keep the cumulative first share X(j)/f(j) on eligible sites. Assign the site to the first set when that sign's cumulative floor increases, and to the second otherwise. Every increment is zero or one. At every prefix the first signed sum differs from its fractional target by the difference of two floor errors, of magnitude less than one. The second has opposite error. As ∑Z=0 the final two integer totals differ by less than two and hence by at most one. Every interval error is below two, each row costs at most four, and replacing both coordinates costs O(n) per block. The rectangle partition uses every ordered pair once without any independent matching credit or endpoint reuse.

For the resulting restricted weights X₁,Y₁, both self-forms equal −min(a₁²,a₂²)/8+O(n²/L⁷), and B(X₁,Y₁) has the opposite leading term. Their sum with both mixed orders is exactly W. The [signed rotation reconstruction](SignedArc.md) costs at most two for the full form at constant-error depth. The OneProduct and common-row reductions are unnecessary here. The best full-sum estimate used is the unconditional exponential estimate above, with no change of exponent. No original bound, principal window, RH or GRH is assumed. The open step is a gain on the recombined error. The common term W/4 survives in every fractional block.

## Checks and scope

The script uses integer cutoffs and sorted products. At n=112³ the disjoint sets have 156299 and 156320 sites. The two self-forms are 31460 and 32259, with mixed form 32136. They do not yet exhibit the eventual signs. At n=N³ for N=500,1000,2000 the exact numerator m²B(Z,Z) is negative in all three tests. Finite prime spacing can dominate the separate counts. These checks alone do not prove an asymptotic.

Nucleus Lean and leanchecker verified twelve finite lemmas on the polynomial, response support and sign, algebraic margin, allocation, recombination and rounding. The prime density transfer, asymptotics and application to the actual sites are hand arguments.
