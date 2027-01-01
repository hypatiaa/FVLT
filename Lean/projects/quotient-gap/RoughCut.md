# A logarithmic extension at the coarse cuts

[CutRatio](CutRatio.md) · [TurnCost](TurnCost.md) · [ParentMix](ParentMix.md) · [Lean](RoughCut.lean) · [Nucleus replay](RoughCut.log) · [Exact experiment](rough231.py) · [Data](rough231.csv)

**Independent hand estimate with finite Lean lemmas.** At the coarsest split, the previous absolute count allowed bounded reduced distances. We can now go to a constant times log X, (log X)² or (log X)³ when one, two or three specified entries of (m,r,s) are prime. The proof applies more generally to entries with no small prime factors. This increases the range of removable pairs. It does not improve the unconditional hit exponent.

## Uniform statement

Use the band (X,floor(√3 X)] and f=μ restricted to sites coprime to six as in CutRatio. For two adjacent halves of length L and cut b, count supported pairs x≤b<y, one from each half. Set m=gcd(x,y), r=x/m, s=y/m, t=s−r. Let Y=log X, D=floor(X^(1/100)). Call an entry eligible if prime or divisible by no prime ≤D. Fix any subset of d positions in (m,r,s), 0≤d≤3, and require those entries to be eligible. For sufficiently large X, uniformly in b and

    X^(16/25)/4 ≤ L ≤ 2 X^(2/3),      1 ≤ T ≤ X^(3/100),

the number of these pairs with t≤T is

    ≪ L T / Y^d.                                                    (1)

There is no assumption on how the cut is selected. Padding does not enlarge the supported band. The proof uses absolute counts, so the same bound holds for the absolute value of their signed sum with any additional unit phases. This includes the original pen at phase parameter u with factor exp(π i u m t). At zero frequency f(x)f(y)=μ(r)μ(s). Distinct pairs can share sites. No pair incidence creates matching rights.

## Elementary sieve calculation

Here is the upper-bound square argument used below, included to specify the uniformity. On any interval of length V, exclude ν=1 or 2 specified residue classes modulo each odd prime p≤D not dividing t. With two classes take 0 and −t, distinct by construction. For one class we may take either. The surviving count is

    ≪ V (t/φ(t))^ν / Y^ν + D^6.                                    (2)

For one excluded class at every odd prime use t=1. With no restriction use V+1.

Let S consist of squarefree integers ≤D composed of sieving primes, including 1. Write g(p)=ν/p and h(p)=g(p)/(1−g(p)), extended multiplicatively over squarefree numbers. Put G=Σ_{q∈S} h(q). Use weights

    λ_a g(a) = Σ_{q∈S, a|q} μ(q/a) μ(q) h(q)/G.

Then λ_1=1 and |λ_a|≤1/g(a)≤a. For each integer square the sum of λ_a for which every prime of a sees an excluded residue. A survivor contributes 1. The Chinese remainder theorem gives a main term V g(lcm(a,c)) for the joint count with error ≤ν^ω(lcm(a,c))≤D². There are at most D² ordered terms, and each coefficient product costs at most D². Thus the error costs at most D^6.

The normalized main term equals

    Σ_{q∈S} (1/h(q)) (Σ_{a∈S, q|a} λ_a g(a))² = 1/G.

Indeed g(lcm(a,c))/(g(a)g(c))=Σ_{q|gcd(a,c)}1/h(q) by multiplication over primes. Substitution of the weights leaves μ(q)h(q)/G in the inner sum by divisor inversion. All intermediate divisors belong to S.

For a lower bound put Z=floor(√D), and let B be the reciprocal sum over j≤Z coprime to 2t. Removing multiples of each new p from the remaining sum loses at most 1/p of it, by dividing those multiples by p. Hence B≥(φ(2t)/(2t)) log(Z+1). For ν=2 take two such integers independently in the finite product sum B². Exclude squares dividing either integer and primes dividing both. For each odd prime the loss is at most 3B²/p². The sum over odd integers ≥3 of their reciprocal squares is at most 1/9+1/6 by integral comparison. Thus at least B²/6 remains. The surviving ordered factorizations of q≤D contribute at most 2^ω(q)/q≤h(q). For ν=1 the same square exclusion alone retains a fixed fraction of B. This proves (2). No distribution of Möbius signs is involved.

Finally Σ_{t≤T}(t/φ(t))² ≪ T. The prime 2 costs at most 4, and for odd p the local factor is ≤1+4/p. Expand the product, count multiples of each squarefree divisor a by T/a, and bound the remaining product by exp(4 Σ_{j≥2} j^(−2)).

## Applying the sieve twice

Fix t. Pairs with m≤X^(11/20) cost at most t X^(11/20), because floor(b/m)−r ranges from 0 to t−1. This is O(X^0.58) per t. For larger m all three entries exceed D: indeed mt<2L implies r>Xt/(2L), while r<2 X^0.45. Thus an eligible prime also passes the small-prime exclusions.

Split r into dyadic intervals [R,2R) starting at R₀=Xt/(2L). Write ν for the number of required positions among r,s and a for the 0 or 1 constraint on m. By (2) the possible r in one interval number at most

    ≪ R (t/φ(t))^ν / Y^ν,

since R≫X^(1/3) absorbs the sieve error. For each r the cut requires b/(r+t)<m≤b/r. For nonempty cuts b<2X, so the interval has length at most 2Xt/R². Applying (2) with one class and sieve parameter t=1 if a=1, or counting directly otherwise, gives

    ≪ Xt/(R² Y^a)

choices. Indeed R≤2X^0.45 implies Xt/R²≥X^0.10/4, absorbing D^6 and rounding uniformly. Dropping all other conditions only increases the bound. Summing the resulting geometric series in 1/R gives O(L (t/φ(t))^ν / Y^(a+ν)). This absorbs the small m part as well. Summation over t proves (1). In particular no conjecture on prime pairs or short-interval signs enters.

## Composite entries with a small factor

There is a further extension. Let 1≤Z₀≤X^0.005. A specified entry may now be a product of an integer ≤Z₀ and an eligible integer. The right side of (1) acquires at most a factor (1+log Z₀)^d. For example Z₀=exp(√Y) eventually qualifies and each specified position still saves a factor of order √Y.

For the large-m part fix the small factors c,u,v of m,r,s respectively, putting 1 at unrestricted positions. The supported triple is pairwise coprime by squarefreeness of x,y and the gcd definition. In particular gcd(u,v)=1. The two conditions u|r and v|(r+t) give a single progression of step uv. For the linear forms r/u and (r+t)/v at required positions, outside primes dividing uvt the forbidden classes in the progression parameter are distinct and have the same multiplicity ν as before. The quotients exceed D for large X. Apply the square argument with those excluded primes omitted. This replaces R by R/(uv) and t/φ(t) by at most (t/φ(t))(u/φ(u))(v/φ(v)). For m=cj use the sieve on j in an interval of length at most 2Xt/(cR²). The new lengths used for upper bounds are still at least a constant times X^(1/3−0.01) and X^(0.10−0.005) respectively. All D^6 errors are absorbed before summing over factors.

The cost of each required position is therefore at most a constant times

    Σ_{a≤Z₀} (a/φ(a))²/a ≪ 1+log Z₀,

by the previous average and dyadic grouping. Small m is counted only once by the original trivial bound. Multiple representations are used only for this upper bound on the union. Each removed cross product is subtracted once. This extension still misses entries without an eligible quotient after removal of any allowed factor.

## Transfer and limits

Use the previous H,h,K and L=H/2^(k+1) with H the largest power of two ≤h². At the widths of (1) remove all pairs with

    t ≤ 2·2^floor(k/2) Y^d

where d counts eligible entries (or just prime entries). Take the union once, partitioning by the exact set of entries. Here 2^k≪X^(2/3−16/25), so even the largest cutoff is eventually below X^0.03. For the composite extension replace Y by Y/(1+log Z₀) in the cutoff. For smaller L use the original CutRatio cutoff 2·2^floor(k/2) for everyone. Hence the number removed per cut is O(L 2^(k/2)) at every width. The coarsest split eventually lies in (1).

Let A,B be the real half sums. Retain z=|A+B| and let F be the remaining signed cross sum. CutRatio.stable bounds the change from the true reversal to the nonnegative solution e of e(e+z)=max(0,−F) by the square root of the removed count. Thus the two top-K sums differ by O(Kh 2^(−k/4)), regardless of changing rankings. The total error times h is O(N). Geometric decay for the far test would imply geometric decay for the full one, and conversely with possibly slower rate. Neither decay nor the needed coarse first moment is proved. No hit bound, principal window, RH or GRH enters this comparison. For arbitrary composite entries with small prime factors this sieve gives no logarithmic extension.

## Audit

Run python rough231.py with NumPy. This exact finite check takes the coarsest split, with W=floor(7 floor(log₂ X)/10) replacing log X, and uses only prime flags. The column kept counts the selected pairs removed from AB. The direct enumeration verifies the original cross product and cofactor sign identity. The shuffle uses the same sites and prime classification. The three-prime class has product +1 because both reduced cofactors are prime. The two-prime sign is not fixed. At X=1000000, the two selected classes with three and two prime entries respectively contribute +962573 and −623615, versus −747 and −2967 shuffled. At X=4096 the two-prime class contributes +785. No asymptotic sign conclusion follows.

Nucleus Lean checks the square majorization, abstract finite diagonal expansion, evaluation given the transformed weights, weight and remainder bounds, interval algebra, odd-prime factor estimate and scalar transfers. CRT counts, the sieve specialization and inversion, harmonic estimates, dyadic summation and ranked application are hand proofs. The next question is whether common small factors can be separated while retaining enough signed information to bound the remaining pairs. Sieve sparsity alone does not control them.
