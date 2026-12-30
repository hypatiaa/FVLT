# Farey addition across nested Vernier scales

[Lean declarations](VernierFarey.lean) · [Integer reference](vf_check.py) · [Matching audit](vf.csv)

For positive n put H = floor(√3 n). Let V consist of the D squarefree integers coprime to six in (n,H]. The ordered quadratic sum W uses μ(d)μ(e)K(d,e), where K = 1 + [3n² < 2de ≤ 4n²]. Our target remains |W| = O(n), independently of the principal window, RH and GRH.

## Two different mediants

For m = 6k, k positive, (m−1)/m and m/(m+1) are Farey neighbors with determinant one. Their mediant is (2m−1)/(2m+1). The determinant calculation is precisely (m−1)(m+1) = m²−1. Thus 29·31 = 899 and 899·901 = 809999. The operation of squaring the center and the operation of taking a mediant are distinct.

To put the two teeth themselves on the denominator axis take

    (3k−1)/(6k−1) ⊕ (3k)/(6k+1) = (6k−1)/(12k).

Here ⊕ adds numerators and denominators. For example 14/29 ⊕ 15/31 = 29/60 and 449/899 ⊕ 450/901 = 899/1800. The latter denominators are both squarefree semiprimes. Their Möbius signs agree. At n = 640 they lie in V with K = 2 and give +4 together in both orientations. At n = 900 the lower tooth is outside V.

## A reversible address for every strict pair

Take d < e, g = gcd(d,e), a = d/g, b = e/g. With both physical denominators divisible by g the determinant must be divisible by g. First strip the multiplier and retain it separately. Solve av−bu = 1, translating (u,v) by multiples of (a,b) so 0 ≤ u < a. Then 0 < v ≤ b. The parents u/a and v/b are consecutive in Farey order b, as every intervening fraction has denominator at least a+b. Their mediant t/q has q = a+b and t = u+v. The relation at−qu = 1 makes t/q reduced.

    forward    q = a+b,  t = inverse of a modulo q in [1,q−1]
    inverse    a = inverse of t modulo q in [1,q−1],  b = q−a
    endpoints  (ga,gb)
    strip      6n² < g²(q²−(b−a)²) ≤ 8n²
    sign       μ(a)μ(b) = c_d(e)c_e(d)/φ(g)²

The middle expression in the strip is 4de. Keep the diagonal separately and double the strict-pair contribution once. This reconstructs W exactly. A viewer should key each term by (g,t,q), preserve Ω of each endpoint and use the physical sum gq as a grouping control. At fixed gq every endpoint has a unique possible partner. Edges in that group form a matching. An endpoint can recur at another sum, so a second group supplies no automatic extra capacity.

## What the nested family can cover

Test edges g(m−1),g(m+1) with both endpoints in V. The nested subset uses m = (6k)². All further repeated squarings are included. The expanded family uses every m = 6k. In both families select opposite Möbius signs for row cancellation. Every endpoint sum is divisible by twelve. For j = 3,4 let χ_j be the real sign distinguishing the two unit residues modulo j. Each opposite-sign edge preserves both μχ₃ and μχ₄. This restricts possible partners without proving a signed bound.

**Nested coverage.** Write L = H−n. At center m the number of possible multipliers is at most L/(m−1)+1 by counting the lower endpoints. There are O(√n) square centers. Since 36k²−1 ≥ 35k² and Σ k⁻² ≤ 2, even ignoring sign and overlap at most 4L/35 + O(√n) sites can be touched. Meanwhile D ≥ (1/3−1/25−1/10)L − O(√n). Indeed remove multiples of squares of odd integers ≥5 from the units modulo six, bounding the reciprocal square sum by 1/25 plus half the integral from 5 to infinity. Thus a positive linear population is outside the nested family.

**Even the expanded family pays for long edges.** Fix an integer G ≥ 7. Consider sites d = 150t+23 with no prime divisor ≤ G. Such integers are already coprime to 2,3,5. For unit dilation d must be the lower tooth and its partner d+2 is divisible by 25. Every remaining admissible edge touching d has multiplier g dividing d and g > G. Its length is 2g.

By the Chinese remainder theorem the progression avoiding primes 7 through G has density (1/150) times the product of (1−1/p) over these primes. This product is at least √(5/G) by including all odd integers j from 7 through G and using (1−1/j)² ≥ (j−2)/j. Removing remaining square multiples costs at most L/G + O(√n). Thus for each fixed sufficiently large G the number M of protected sites is at least c n/√G for all sufficiently large n with an absolute c > 0. The starting threshold may depend on G.

For any matching leaving U sites unused with total displacement J, at least (M−U)/2 long edges are required. Thus G M ≤ J + G U. If U = o(n), then liminf J/n ≥ c√G for each sufficiently large fixed G. Taking G arbitrarily large rules out J = O(n). This obstruction applies before imposing the opposite-sign condition. It does not give a lower bound on signed phase variation or on W.

## Keep the signed boundary terms

Define R(i) = Σ_{e in V} μ(e)K(i,e) for every integer n < i ≤ H. For an opposite-sign matching orient each edge from a to b with a < b. Write F(j) = Σ μ(a) over matched edges a ≤ j < b. For the unused sites U₀,

    W = Σ_{d in U₀} μ(d)R(d) + Σ_{n<j<H} F(j)(R(j)−R(j+1)).

Each matched row enters once. The inner columns still implement the original quadratic form, with no matching credit. Each column has a single contiguous indicator interval, so Σ |R(j)−R(j+1)| ≤ 2D. Consequently |F| ≤ B would bound the matched part by 2BD. Uniformly bounded F would itself be a strong additional hypothesis. F equals the signed prefix of the matched rows and is fixed by their set independently of how they are paired. The displacement obstruction concerns unsigned crossings. A direct estimate for the signed sum could be weaker than a supremum bound.

## Checks and limits

The script constructs maximum bipartite matchings and verifies equal-size vertex covers for both graphs. At n = 184020 there are 40950 sites. Square centers allow 755 disjoint opposite pairs and the expanded family allows 13141. The selected expanded matching contributes +360 and unused rows contribute −13138. This particular split depends on the matching. Their total −12778 is invariant. At the listed cutoffs through 2000 the script also reconstructs every pair via its mediant, checks the fixed-sum matching property and compares with the full sum.

Lean verifies the polynomial and determinant identities, existence of integral parents, mediant equations, fixed-sum uniqueness, congruence and gap lemmas, scalar charge and sieve steps, and the conditional signed estimate. The asymptotic counts, application of the variation bound and graph interpretation are hand arguments. The numerical matching certificates are finite checks. The uniform signed bound and global disjoint cancellation remain open.
