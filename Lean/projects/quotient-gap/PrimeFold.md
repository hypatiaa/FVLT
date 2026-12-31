# Prime growth and the Clifford seam

[Lean](PrimeFold.lean) · [Nucleus replay](PrimeFold.log) · [Exact test](prime134.py) · [Clock](OrientedClock.md) · [Phase balance](PhaseSix.md)

## Which space is a Möbius band?

Use unit coordinates u,v on the Clifford torus, suppressing the common normalization by √2. On exchanging u,v the product stays fixed and u conjugate(v) conjugates. Thus a symmetric product mask descends to the unordered pair space. The antisymmetric determinant changes sign.

**Hand proof of the quotient.** Write the product as z² with z=exp(π i s), 0≤s≤1. Every unordered pair over this product is {zw,z conjugate(w)} with w on the upper unit semicircle. The real number x=Re w in [−1,1] specifies w uniquely. When z changes to −z the same unordered pair uses −conjugate(w), sending x to −x. The parameter rectangle therefore glues (0,x) to (1,−x). The induced continuous bijection is a homeomorphism by compactness and the Hausdorff property of the finite-group quotient. This is a Möbius band. Its single boundary is the diagonal u=v and its center line is u=−v. The ordered torus and the discrete occupied sites are different spaces. Lean checks the exchange, seam and diagonal algebra. No claim that all points of the surface are arithmetically occupied.

## Weighted classes by a second measurement

Use V, Q, J and H from OrientedClock, M=Σ g(a), N=6Q. Let t=J(a)+J(b). Sum the ordered weights g(a)g(b) against H(t) to get A and against H(t+3Q) to get B. The shift here acts on the product coordinate, distinct from swapping the two sites. Half-period differences are antiperiodic. Hand application of the rank order and integer translation gives

    A: 3n² < 2ab < 4n²
    B: 16(ab)² < 27n⁴ or 3(ab)² > 16n⁴.

Indeed the second interval is 2Q < |t| < 4Q. Compare the logarithmic sum to ±2. None of the boundaries occurs by valuations at 2 or 3. In the full real Fourier sum, shifting by 3Q multiplies mode k by (−1)^k. Nonconstant multiples of three have zero mask weight. Thus with the exact cotangent weights of OrientedClock the contributions are

    classes 1,5 together   O = (A−B)/2
    classes 2,4 together   T = (A+B)/2 − M²/3
    classes 0,3 together     = 4M²/3 including the original M²
    W = 4M²/3 + T + O = M² + A.

Conjugate residues split their real total equally. Odd active frequencies have the highest conductor 3·2^(1+log₂ Q). Even active frequencies carry all lower conductors. The opposite-region term B cancels exactly between the two groups. Lean verifies the algebra from the two response equations. The Fourier identification is by hand.

    n     D     M      A     B      O         T        W
    900   201  −11    133   116    17/2     505/6     254
    2000  447   −7    203   198     5/2    1105/6     252
    5000 1117    5   −513    48  −561/2   −1445/6    −488

The script checks both masks on every ordered pair by exact rational ranks and integer products. Each site has a single coefficient. No additional matching capacity is credited to its appearances in the transform.

## What the growth law adds

Lean proves that g(1)=1 and the fresh-prime flip on every edge determine μ on squarefree inputs by strong induction. Every closed walk with unit height steps has even length, so no sign reversal accumulates on such a loop. No prime multiplication stays inside V. At cutoff √3 n, even enforcing every fresh-prime edge from parents greater than one still permits changing any prime above n. Such primes have no children under the cutoff and their only parent is one.

**Hand test of the weakened law.** Choose m distinct primes in each of (n,1.05n] and (1.26n,1.32n], meaning m is even. Keep the background fixed. Give the low group one sign and the high group the other. Compare to splitting each group evenly. Include the reversal of each assignment on the selected sites. The four totals M coincide with each other and may differ from the actual Möbius total. Only high-high products of selected sites enter A. The two reversals cancel the respective interactions with the background. The first pair of W values minus the second pair gives 2m². Lean checks this last algebraic identity. At n=900, m=6, M=1 the check gives 318+102−158−190=72. By the prime number theorem in fixed proportional intervals one may take m of order n/log n. Thus at least one modified absolute value is at least m²/2. This argument changes the root edges. It is no counterexample to the complete law.

## Transfer test and remaining estimate

The candidate [GLn code definitions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Defs/Code.lean#L17-L49) combine prime independence, quantitative shift control and faithfulness with further structure. Mapping all fresh primes to the same sign fails independence immediately, since 5 and 7 have identical sign images. Keeping prime labels restores distinct prime powers by unique factorization. For squarefree a>1 allocate log p/log a to the edge from a/p for every p dividing a. These nonnegative shares sum to one by the product formula. Lean checks the normalized allocation algebra. This gives the exact hand identity for any test function F

    Σ_{a in V} μ(a) F(a)
      = −Σ_p Σ_{b: pb in V} μ(b) F(pb) log p / log(pb).

It preserves endpoint weight without treating multiple parents as additional copies. It provides no disjoint matching theorem. A quantitative estimate on the joint shifted correlations, including the contribution b=1 and the total square, is still needed. No transfer of a GLn inequality, original bound, principal window estimate, RH or GRH is assumed. The uniform bound remains open.
