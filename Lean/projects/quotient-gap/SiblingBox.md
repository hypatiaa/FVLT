# Two sibling pairs at one moving cut

[CrossHalf](CrossHalf.md) · [SiblingGap](SiblingGap.md) · [Lean](SiblingBox.lean) · [Nucleus replay](SiblingBox.log) · [Experiment](siblings223.py) · [Data](siblings223.csv)

**Independent partial bound, by hand.** A positive family of rectangles has an absolute bound on the required scale. A smaller family saves a logarithm. No running moment, principal window, RH, GRH, statistical independence or prime-pair asymptotic is needed. The complement still requires signed cancellation.

## The family

Use the padded CrossHalf band, 2≤X, 2≤H≤X^(2/3), h=H/2, L=log X. Integrate over starts y with dy/X. The four distinct supported sites x,v in (y,y+h] and u,w in (y+h,y+H] give weight M(x,u)M(v,w), using all CrossHalf masks and log shares. Its magnitude is bounded by 16 since each site's total share is at most log(√3 X)/L≤2.

Call two sites siblings if they are ap and aq for distinct primes p,q. Their parent a is necessarily their gcd. The parent may be composite or one. This test concerns the physical sites even if the selected Fourier label is another factor. Both fresh multiplications reverse orientation, so μ(ap)μ(aq)=μ(a)²=1. The incoming pens have common sign and their ratio of phases is exp(π i s a(q−p)). This is the prime-generated displacement in the original pen. Here we bound the unmodulated contribution and hence also its absolute envelope at any unit phases.

Allow any of the three perfect matchings into siblings. For parents a,b put g=gcd(a,b) and

    J(a,b) = max(ab√g, g³).

Let P(T) be the integrated contribution of ordered rectangles admitting at least one such matching with J(a,b) ≥ H²/T. Use the first qualifying matching in a fixed order for ownership. All four physical sites remain distinct. There is no additional matching credit from a second witness. For every T≥1,

    0 ≤ P(T) ≪ H² T / L².

In particular for L≥1, T=L² gives O(H²) and T=L gives O(H²/L) on the stricter family. For the first choice the residual test is equivalent to CrossHalf's uniform upper estimate, by adding or removing a nonnegative O(H²) term. For bounded X all sites have bounded count. This is a saving on a specified population only.

## Exact difference coordinates

Write A=v−x, B=w−u, t=u−x. Subtract h from each right site. All four resulting coordinates must lie in one window of length h. Thus the joint start length is

    (h − diameter{0,A,t−h,t+B−h})₊.

This formula works for real widths. For integral widths h it counts integer starts exactly. For integral h,A,B the sum over integer t of these lengths equals (h−|A|)₊(h−|B|)₊ by counting left placements then translated right placements. The integral in t gives the same formula for real widths. Do not use two independent overlap factors at fixed t.

Geometry alone is expensive. For example in two adjacent integer intervals of length h, positive differences A=B between 1 and h/2 already give order h³ rectangles without the arithmetic masks. More generally the count for gcd(|A|,|B|)>D is O(h⁴/D) for D≥1 by summing over common divisors. This is sharp up to constants for 1≤D≤h/8 by taking D<d≤2D and A=da, B=db with 1≤a,b≤floor(h/(2d)) coprime. At least a fixed fraction of the pairs are coprime since Σ_{j≥2} 1/j²≤3/4. Each admits at least h²/4 placements. A common prime of all three increments is stronger. For a fixed p≤h all four then lie in one residue class, with O(h⁴/p³) placements summed over classes. Summing over primes above h/log(2h)^(1/4) gives O(h²/√log(2h)) by the interval prime bound below and dyadic grouping. This last estimate is separate, with no second credit on overlaps.

## A short sieve proof

The large-gap argument in SiblingGap used the least prime as owner and a lower bound for the parent. Here the gaps between the two prime children vary freely. Instead we need two upper counts. We include the derivation to make the dependence explicit.

On any interval of length N≥1 there are O(N/log(2N)) primes. On such an interval the number of integers m with m and m+k prime, for integer k≥1, is

    ≪ (N/log²(2N)) (2k/φ(2k))².

To prove both, let j=1 or 2 and Q=2 or 2k respectively. Ignore primes dividing Q. At every remaining prime remove the j distinct classes 0 (and −k when j=2). Let Z=N^(1/12), and use the divisor-closed set of squarefree d≤Z prime to Q. Set f(p)=j/p, g(p)=f(p)/(1−f(p)), both extended multiplicatively on squarefree integers. Put G=Σ g(d). Define

    Y_r = μ(r)g(r)/G,     λ_d f(d) = Σ_{d|r} μ(r/d)Y_r.

Finite divisor inversion gives Σ_{r|d} λ_d f(d)=Y_r where d is summed over multiples of r. Also λ₁=1 and |λ_d|≤1/f(d)≤d. For a survivor, the sum of λ_d over d for which m lies in the removed classes at every p|d is one. Square and sum over m. By the Chinese remainder theorem each lcm l selects j^ω(l) classes, hence count N f(l)+O(j^ω(l)). The main quadratic form is

    Σ_{d,e} λ_d λ_e f(lcm(d,e))
       = Σ_r Y_r²/g(r) = 1/G,

since 1/f(gcd(d,e))=Σ_{r|gcd(d,e)} 1/g(r). The total counting error is O(Z⁶) by bounding the two coefficients by Z each, the number of classes by Z² and the number of pairs by Z². Cases where a prime value itself is ≤Z cost O(Z). Thus the upper bound is N/G+O(√N+Z).

For j=1 the harmonic weight of odd squarefree integers ≤Z is ≫log(2Z) by removing odd prime squares (the sum of odd inverse squares from three is ≤1/9+1/6). For j=2 use pairs a,b≤√Z coprime to Q individually, weighted by 1/(ab). The single harmonic sum is at least φ(Q)/Q times the unrestricted sum, by separating the part supported on primes of Q and extending that part to infinity. Discard pairs with p²|a, p²|b or p dividing both for some p outside Q. Their fraction is at most 3(1/9+1/6)=5/6 by division and the decreasing integral bound on the odd inverse squares. For the remaining pairs d=ab is squarefree with at most 2^ω(d) such decompositions, and g(d)≥2^ω(d)/d. This proves G ≫ (φ(Q)/Q)² log²(2Z) and the asserted counts, enlarging constants at small N.

Finally Σ_{k≤K}(2k/φ(2k))²≪K for K≥1. Expand over squarefree odd divisors using the factors (1−1/p)^(−2)−1=O(1/p), then bound the count of multiples by K/d. The resulting Euler product converges by Σ 1/p²<∞.

## Combining the two parents

Let F_a(y) count ordered prime siblings with parent a anywhere in the full window of length H in the band. We may enlarge the count by ignoring support, signs and the cut. We have a≤H when the count is nonzero. Two different estimates matter:

    sup_y F_b(y) ≪ H² / (b² log²(2H/b)),
    ⟨F_a⟩ ≪ H² / (a² L²).

The first squares the interval bound at length H/b. For the second, fix a positive gap k≤H/a and count the smaller prime in (X/a,√3 X/a]. The log of twice the interval length is comparable to L for large X because X/a≥X^(1/3). Use the two-prime estimate, sum the gap factors, allow both orders, and charge at most H/X for the common start interval. This uses no favorable distribution of starts. No product of two mean estimates is used.

A union bound over the three matchings and parents therefore costs at most a constant times

    (H⁴/L²) Σ 1/(a² b² log²(2H/b))

on the specified parent region. Even this enlarged sum permits repeated sites only as a nonnegative counting majorant. It is never a physical allocation. Write a=gr,b=gs and discard coprimality after substitution. For g³≥H²/T the sum is O(T/H²) by the g⁻⁴ tail. For ab√g≥H²/T we need r≥H²/(Tg^(5/2)s). Summing r⁻² above this threshold costs O(Tg^(5/2)s/H²), even for thresholds below one. The remaining sum is at most

    O(T/H²) Σ_{g≤H} g^(−3/2) Σ_{s≤H/g} 1/[s log²(2H/(gs))] ≪ T/H².

Indeed on each dyadic range 2^j≤H/(gs)<2^(j+1) the harmonic sum is bounded and the inverse log square costs O((j+1)⁻²). This proves the claim. Replacing the pointwise prime count by a trivial site count here would lose a logarithm.

## Checks and limits

Lean and leanchecker on Nucleus check the common interval, sibling displacement and sign algebra, finite weighted square rearrangement, scalar normalization, sieve and summation inequalities and the residual implication. The divisor inversion, analytic sieve estimates, start integration and uniform theorem above are hand proofs.

Run python siblings223.py > siblings223.csv. Ten small rational sieve checks use j=1,2 and k=1,2,6,30,210 with divisors below 70. At five scales the script sorts the four physical sites, tests each of the three possible sibling matchings, and uses the maximum score once. For each set the two cross-edge arrangements and their reversals have total weight twice the sum of the two products. In these examples H^(1/10)<5, so a legal edge is coprime on supported sites. Counts and signs are exact, logs, score thresholds and normalized totals floating. The shuffle preserves support and labels but destroys the guaranteed sibling sign.

At X=6000,H=64 there are 922415 active four-site sets, 23276 with a sibling matching and 14224 with several. Only 184 qualify at T=L² and one at T=L. At X=16000,H=48 the positive component exceeds the small signed total. Finite proportions give no uniform control of the remainder.

The next estimate is the signed interaction of a single sibling pair with an unrestricted pair. Squaring the unrestricted count would lose the gain. Keep its two endpoints and signed cofactor rows together. The full fourth moment, hit bound and independent cancellation remain open.
