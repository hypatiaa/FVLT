# What complementary characters cancel

The entire nonprincipal even family assigns coefficient −1 to each distinct ordered pair. There is a uniform endpoint-disjoint bound for the **late** part after summing the shells. The remaining early part is equivalent in size up to a linear allowance to the open estimate. No principal-window estimate, RH or GRH is used.

## The two scales

Use the [Helix character normalization](GaussShift.md). For n ≥ 2 put H = floor(√3 n), V = the squarefree integers coprime to six in (n,H], D = #V. Set

    g(a,b) = μ(a)μ(b)(1 + [3n² < 2ab ≤ 4n²])
    W = Σ_{V×V} g(a,b)                  A = Σ_{a∈V} g(a,a)
    Q_j = 4·2^j                         q = Q_k the first power of two > 2H
    m = 2^k                             T(χ) = Σ_{V×V} g(a,b) χ(b/a)

Here b/a uses the inverse modulo the character modulus. R is the sum of T over all nonprincipal even characters modulo q. For each j let F_j sum T over all even characters modulo Q_j, including the principal. By parity projection

    F_j = 2^j Σ_{a ≡ ±b mod Q_j} g(a,b),    F_0 = W,    F_k = mA.

The two alternatives are disjoint on odd sites. Hence the complementary sum R = Σ_{j=1}^k (F_j−F_{j−1}) = mA−W. This is an aggregate assertion. An individual twist has a different normalization.

## A Ramanujan sum gives the Vernier difference

Modulo sign every odd residue modulo Q_j is a unique power of 5 with exponent modulo 2^j. Indeed v₂(5^(2^i)−1) = i+2 by squaring starting at 5−1, since the other factor is 2 modulo 4. These powers exhaust the residues 1 modulo 4. Negation supplies the other half. Write b/a = ±5^ℓ modulo q and reduce at every level. The characters newly appearing at j ≥ 1 correspond to odd frequencies modulo 2^j. The sum over odd frequencies is the full geometric sum minus its even part,

    c_{2^j}(ℓ) = 2^j [2^j divides ℓ] − 2^(j−1) [2^(j−1) divides ℓ].

For a ≠ b put t = max(v₂(|a−b|),v₂(a+b))−2. Exactly one of the two arguments is divisible by four. Thus 0 ≤ t < k and agreement up to sign holds exactly through t. The successive coefficients are 1,2,…,2^(t−1), then −2^t, then zeros. The positive list is empty at t = 0. The signed total is −1, against absolute cost 2^(t+1)−1. A diagonal pair contributes m−1. There is no residual logarithmic charge for separate levels in this accounting.

## Where endpoint disjointness holds

Let Q* be the smallest power of two at least 4 and strictly above H−n. We have Q* ≤ q/2 since q/2 > H. Assign each unordered distinct pair once to its last agreement t and retain a factor of two for the ordered sum. Let B sum these weighted g terms for Q_t ≥ Q*, and L sum the rest.

Every late pair satisfies Q* dividing a+b, since distinct representatives cannot agree modulo Q* in this band. For a fixed a, two partners would differ by a multiple of Q* smaller than Q* in absolute value. Symmetry therefore gives a matching across **all** late levels together. Each edge costs at most four counting both orientations. Thus

    |B| ≤ 2D,    0 ≤ A ≤ 2D,    R−mA = −A−B−L,
    |(R−mA)+L| ≤ 4D,           ||R−mA|−|L|| ≤ 4D.

This bound applies after combining the shell coefficients for each pair. Raw high-conductor contributions can be large. No endpoint credit from B is spent on L. The diagonal is an algebraic term. The early sum still contains at least D(D−2) ordered entries, and distinct early pairs can share vertices. Replacing μ by +1 on the same sites gives L ≥ D(D−2) with identical projection geometry. This control isolates the need for sign information and says nothing adverse about the actual Möbius estimate.

## Checks and limits

Run python fold_check.py with gauss.csv beside it. The [eight cases](fold.csv) compare the power-of-five ratio histogram with integer last-agreement bins at every level and with the earlier totals. The shell list starts at modulus eight. At n = 900, A = 254, B = −4 on 22 edges, L = 4. At 2000 the values are 562, 20 and −330. The finite cancellation at 900 is special to the data tested.

[Lean](ConductorFold.lean) and the [replay](ConductorFold.log) cover the parity projector, scalar response, telescoping, exit uniqueness, variation, band geometry, reflected sum bound and conditional transfer. The character indexing and its application to this population above are hand arguments. The Python cases are separate evidence.

## Cross-check against other routes

* [Alpöge source links and normalization](GaussShift.md). At a6ac91a4, avgMF uses hE.kill for single-term isolation. The parity step transfers. The complementary terms here generally survive. The ch_core conclusion retains an epsilon loss and SigA under additional shift hypotheses.
* constantterm/gln at 9924a353, GaussianModel/Foundations/Orbits/Integrals.lean, crossings_of_bezout. Its aggregate crossing hypothesis has to be supplied before optimization. Counting last agreements provides no comparable positive crossing bound for this signed strip.
* grh-lean at 72fead10, grh/src/New/Reduction/MainInequality.lean, star_inequality. The spanning forms and lower comparison on one lattice are substantive inputs. Repeating nested projections supplies no such norm comparison.

These are checks of specific proof steps. The next target is a bound on the signed early sum L uniform in n, with any matching argument accounting for shared vertices globally. The character identity alone rewrites that obligation.
