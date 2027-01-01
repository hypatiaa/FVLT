# One sibling across six placements

[CrossHalf](CrossHalf.md) · [SiblingBox](SiblingBox.md) · [Lean](OneSibling.lean) · [Nucleus replay](OneSibling.log) · [Python](one224.py) · [CSV](one224.csv)

**Partial hand theorem.** A single pair of prime children of the same parent, anywhere in a four-site rectangle, can be removed from the running test down to parent size H/(log X log(2 log X)). The correction for overlapping witnesses has an independent absolute bound. The single-pair signed contribution costs the square of the running fourth norm, compared with its fourth power in the test. This gives a reduction, with no uniform bound on that norm assumed or proved.

## Statement

Use [CrossHalf](CrossHalf.md) with 2≤X≤Y, 2≤H≤X^(2/3), h=H/2, L=log X. Work with L≥2 since smaller bands are bounded. Integrate over real starts with dy/X, denoted by angle brackets. Write B for the maximum of one and the running supremum of the fourth norm of the sum in width K divided by √K, over bands through Y and 1≤K≤X^(2/3) at each base X. The signal f is μ on (X,√3 X] restricted to integers prime to six, zero elsewhere. Work on its support.

Take i,k in (y,y+h] and j,l in (y+h,y+H]. Use the CrossHalf matrix M, whose entries are zero for any shared prime above R, otherwise f(i)f(j) times the sum of a_p a_q over distinct prime labels p|i,q|j exceeding z=√L, with a_p=log p/L. Here R=H^(2/5) for H≤X^(1/10) and H^(1/10) otherwise. Thus |M|≤4. Let D sum M(i,j)M(k,l) for i≠k and j≠l. Write r,c for row and column sums and G for the matrix sum. We use the prior hand bounds ||G||₂ ≪ B²H and max(1,sup ⟨D⟩/h²) ≍ B⁴.

Mark a pair of distinct sites ap,aq with primes p,q and a≥H/T, where

    1 ≤ T ≤ min(H,L log(2L)),     ρ = T/(L log(2T)).

The parent is the gcd, independent of the labels selected in M. Two fresh prime steps reverse the parental sign separately, giving f(ap)f(aq)=1 and relative pen exp(π i s a(q−p)). The other two signs remain free in this estimate. It concerns the unmodulated sum.

Let U(y) count the signed weight of every tuple with any mark once. Let V(y) sum the absolute weights of tuples with at least two marks. Then

    ⟨V⟩ ≪ H² [ρ² + T² log³(2T)/L³],
    ⟨|U|⟩ ≪ H² B² ρ.

At T=min(H,L) the respective factors are O(1/log²(2L)) and O(B²/log(2L)). At maximum T they are O(1) and O(B²). Another unconditional bound on ⟨|U|⟩ is O(H³ T/L²), useful for small H. In particular H≤L allows removal of all siblings at absolute cost O(H²). At all widths the absolute value in the second display is taken after signed summation.

## Counting marks

Let F count ordered marked pairs in the whole window, δ_i the number incident to i, so Σδ_i=F. A contributing parent has H/T≤a≤H. At fixed a put K=H/a. The interval prime count in [SiblingBox](SiblingBox.md) gives at most O(K²/log²(2K)) pairs pointwise. The integrated count is O(K²/L²). Indeed the first prime ranges over an interval of length O(X/a), with log(X/a)≥L/3. Sum the two-prime upper sieve over positive gaps ≤K, double for order and allow at most H/X of start measure per pair. Consequently

    sup F ≪ HT/log²(2T),    ⟨F⟩ ≪ HT/L²,    ||F||₂ ≪ Hρ.

For the first sum group K by powers of two, giving O(H 2^j/(1+j)²) per group. Summing below and above √T gives the bound. The second follows by summing inverse squares and the third by multiplication. Two unrestricted remaining sites give the unconditional small-width estimate.

## Keeping the signs of the other sites

On a marked vertex i=ap, the parent a≤H has at most nine prime factors above R. Including p gives at most ten. Let J be the squarefree d≤H composed of primes ≥5 above R, including d=1. Only 1024 such divisors at most occur on this vertex. Write S_e,T_e for sums on multiples of e in the opposite half, of f and of w(x)=f(x)Σ_{q|x,q>z} a_q respectively. Inclusion and exclusion on shared large primes gives

    r_i = Σ_{d∈J,d|i} μ(d) [w(i) T_d − f(i) Σ_{z<q≤R,q|i,dq≤H} a_q² S_{dq}].

Indeed a shared divisor divides a nonzero difference below H. Once the large conflicts are removed only smaller repeated labels need subtraction. Cauchy on the bounded d-list and Σ a_q²≤4 over q|i give

    |r_i|² ≪ Σ_{d∈J,d|i} [ |T_d|² + Σ_{z<q≤R,q|i,dq≤H} a_q² |S_{dq}|² ].

Use Σ_{i:e|i} δ_i ≤ F separately in each term. Hölder with F and the CrossHalf divided fourth norms O(B√(H/e)) for T_d and S_{dq} gives

    ⟨Σ δ_i r_i² + Σ δ_j c_j²⟩ ≪ B² H² ρ.

Here Σ_J 1/d ≪ 1 and Σ_{q≤H} a_q²/q ≪ 1 over primes by the prime sums in CrossHalf and PrimeDilate. This uses a running norm on unrestricted smaller scales, with no assumption of a uniform value.

Sum first with multiplicity over six placements. For fixed marked vertices the remaining sum is one of

    i,k     r_i r_k − Σ_j M(i,j)M(k,j)             (transpose for j,l)
    i,j     M(i,j)(G−r_i−c_j+M(i,j))               (also k,l)
    i,l     (r_i−M(i,l))(c_l−M(i,l))               (also k,j).

Taking absolute values here costs O(B²H²ρ) in total by twice-product ≤ sum of squares, the weighted row estimate, ⟨F|G|⟩≤||F||₂||G||₂ and H⟨F⟩≪H²ρ. The subtractions enforce distinct physical sites.

## Paying for more than one witness

For k marks the extra multiplicity is at most k choose two, as is the indicator k≥2. Disjoint marks cost O(⟨F²⟩). Meeting marks give three vertices with one free fourth site costing O(H). There are only constantly many slot orders.

* Same parent. Write the three sites as a times p,p+u,p+v with 0<u<v≤K. The three-prime upper count in length N=X/a is O(N log³(2T)/L³). To see this use the SiblingBox square with three excluded classes outside Q=6uv(v−u), Z=N^(1/12), local density 3/p at sieve primes. The same error O(Z⁶+Z) applies since the number of classes is at most the lcm. For the denominator use three harmonic sums through Z^(1/3) coprime to Q, each ≫ (φ(Q)/Q) log(2Z). Discard a prime square in one factor or a common prime in any two. By division the lost fraction is at most six times the sum of odd inverse squares from five, bounded by 6(1/25+1/10)<1. Each remaining squarefree product d has at most 3^ω(d) assignments, covered by the local sieve weights. Finally Q/φ(Q)≤2Σ_{d|Q}1/d ≪ log(2T) since Q≤6T³. Sum K² gap choices and multiply by H/X for starts. Summing a^(-3) gives O(H T² log³(2T)/L³) integrated triples.
* Different parents. The pivot x=ap=bq with a≠b has p≠q and pq|x. Both primes lie between X/H and 2XT/H. Each has a replacement prime at nonzero distance ≤T. In each of O(log(2T)) dyadic blocks of size N starting at or above X/H, the summed two-prime sieve gives O(NT/L²) ordered choices including the replacement, for either direction. For fixed distinct p,q there are at most 2X/(pq) pivots. Each pivot and the replacements determine both neighbors. Only after inserting this bound may we enlarge to the product of the two gap counts. This gives O(X T² log²(2T)/L⁴) triples before averaging and O(H T² log²(2T)/L⁴) after. No independence of primes is used.

This proves the V estimate and bounds the error of counting U with multiplicity. Since ρ is bounded and T log⁴(2T)/L² is bounded in the stated range, the error fits the U bound. Counting correlations gives no matching credit across different rectangles or starts.

## What remains

Take maximum T and subtract U. Outside U also remove the qualifying double pairs of SiblingBox at its parameter L², a nonnegative subfamily costing O(H²). Call the remaining signed sum D*. For E*=max(1,sup ⟨D*⟩/h²), both directions give

    B⁴ ≪ E* + B²,      E* ≪ B⁴ + B².

Absorbing the quadratic term gives E* ≍ B⁴. This equivalence cannot supply a bound on E* by itself. No principal window, RH, GRH or assumed cancellation enters. No new exponent for HitGrid or W follows. The next test is the signed row product for smaller parents, especially when parent one survives. There the count estimate alone can exceed the permitted scale.

## Evidence

Lean checks the finite placement formulas, multiplicity and scalar inequalities, distinct-parent divisibility and prime range. The sieve, weighted row argument, asymptotics and running comparison are hand proofs. Run python one224.py > one224.csv with Python 3. Geometry is integral and weights and cutoffs use floating logs. The test bands have R<5 so crossing edges must be coprime. Integer starts represent unit cells. Counts include starts and ordered tuples with nonzero weight. The last eleven fields divide by Xh². Shuffling signs preserves sites and invalidates the growth law. At X=1800,H=48 maximum T, 125760 tuples have marks and 984 have several. Direct and row formulas are compared at every contributing start. Separate triple checks cover 1189 with 1271 and 1247 (two parents) and 3017 with 3031 and 3073 (one parent). These check the counting geometry only.
