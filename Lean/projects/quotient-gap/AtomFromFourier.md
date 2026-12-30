# Building divisor atoms from the Fourier grid

[Executable reference](probe_check.py) · [Finite checks](probe.csv) · [Lean statements](RadicalProbe.lean)

A Fourier **mode** has an address even when its shell sums to zero. Build the address graph first. Then run the pen along it. This construction assumes a labelled full cyclic grid of size N and integer ticks s. A single summed waveform cannot in general identify absent or cancelled modes.

## 1. Build once per N

For mode k in 0 through N−1 use exp(2π i k s/N). Its least period is d = N/gcd(k,N), since N divides ks precisely when d divides s. Keep the exact period as the vertex key. There are φ(d) modes of exact period d. Every divisor occurs, including 1 for the constant mode.

The modes whose periods divide d form the subgroup of multiples of N/d. Inclusion is exactly divisor order. Draw an edge a → d if a divides d strictly and no intermediate divisor exists. Equivalently d/a is prime. Label the edge by that prime. Each saturated path from 1 to d uses precisely its prime multiset, so its length is Ω(d), counting repetitions. Store the number of distinct labels separately as ω(d).

    lines = histogram(N / gcd(k,N) for k in 0..N−1)
    for d in sorted(keys(lines)):
        parents = maximal proper divisors of d under divisibility
        level[d] = 0 if d == 1 else 1 + level[any parent]
        assert all parents give the same level
        assert sum(lines[a] for a dividing d) == d

For large N factor once and generate exponent tuples 0 ≤ b_p ≤ a_p for N = ∏ p^a_p. Form d = ∏ p^b_p and connect by one allowed increment. This gives the identical graph without enumerating N lines. The level polynomial is ∏(1+z+…+z^a_p). A viewer's local exponent clock has order a_p+1. It is distinct from the period d of the input Fourier mode. Anchor angles, projection and chirality are separate rendering choices.

## 2. Measure at each tick

Let c_d(s) be the sum of the exact-period d modes. The full subgroup sum is d if d divides s and zero otherwise by the finite geometric series. Subtract proper shells in ascending order.

    c[d] = (d if s mod d == 0 else 0) − sum(c[a] for proper divisors a of d)

This uses all proper divisors, including 1 whenever d > 1. For a faster implementation multiply the local factors below. Each is the difference of complete sums at p^b and p^(b−1). Multiplying expands by inclusion and exclusion to keep precisely the primitive modes, since a frequency index must avoid divisibility by every prime dividing d.

| Condition for b ≥ 1 | Local factor |
|---|---:|
| p^b divides s | p^(b−1)(p−1) |
| Only p^(b−1) divides s among the two powers | −p^(b−1) |
| Neither divides s | 0 |

The empty product at d = 1 is 1. At s = 0 every channel gives its multiplicity. At s = 1 this gives μ(d). At R = rad(N) = ∏ p the three exponent cases b = 1, 2, ≥3 give p−1, −p, 0 respectively. Use exact integer arithmetic. Keep missing measurements separate from zeros. Export N, d, prime exponents, Ω, ω, mode count, parent IDs, tick and signed reading. Never merge vertices with identical readings or plotted positions.

## 3. Viewer acceptance tests

Div(900) has 27 vertices, 54 edges and levels 1,3,6,7,6,3,1. The seven channels at Ω = 3 give

| d | 12 | 18 | 20 | 30 | 45 | 50 | 75 |
|---|---:|---:|---:|---:|---:|---:|---:|
| s = 1 | 0 | 0 | 0 | −1 | 0 | 0 | 0 |
| s = 30 | −4 | −3 | −8 | 8 | −12 | −5 | −10 |

All seven readings differ at the radical. In a complete 900-tick scan, 15 ticks separate them and 30 is the first. This means the labelled channels can be distinguished by their values in this example. Their scalar sum alone does not return seven readings.

Div(30030) has 64 vertices, 192 edges and levels 1,6,15,20,15,6,1. All conductors here are squarefree. At its radical the shell readings are positive.

Div(44100) shows why multiple ticks matter. At Ω = 3 and R = 210, both 28 and 45 give −12. Tick 2 gives 2 and 0. The viewer can retain both candidates and ask for the next distinguishing tick. Over a complete grid, distinct primitive shells have disjoint frequency supports, so their time traces cannot be identical. This follows by Fourier inversion.

## 4. Signed interference and no reuse

Use the D squarefree integers coprime to six in (n,√3 n]. Let K(d,e) = 1 + [3n² < 2de ≤ 4n²] and W = Σ μ(d)μ(e)K(d,e). The goal here is |W| = O(n). A common multiple N of the sites can be implicit. Every site divides R, hence c_d(R) = φ(d). The amplitude forgets the explicit sign. The Ω label restores it.

For u squarefree and coprime to 6·41·55, rows 41u and 55u have equal amplitude 40φ(u) and opposite sign whenever both occur. These pairs are disjoint because the first member contains 41 and the second excludes it. Their combined row contribution at e is μ(u)μ(e)(K(55u,e)−K(41u,e)). Thus the constant part cancels exactly, while the strip boundary matters. At n = 40 and e = 61 the products 2501 and 3355 straddle the upper bound 3200.

The reference code groups by equal φ and zips opposite signs in each group. This maximizes the **number** of disjoint row matches within those groups. It charges each row at most once. Columns are summed as part of the original ordered formula and confer no extra matching credit. At n = 184020 the 8601 matches leave 23748 sites. Their paired row contribution is +48039 while W = −12778.

### A uniform obstruction to this matching rule

For every prime p ≡ 3 mod 4 above 3, φ(p) is 2 mod 4. Every active composite has amplitude divisible by 4. Consequently these primes can only match negative sites at equal amplitude. Even if one groups ordered pairs by the product φ(d)φ(e), any product equal to 4 mod 8 forces both sites to have negative sign. The entire class has positive pair sign. This product excludes K, which is always at least one.

Let H(n) count these primes in the band. The class contains at least H(n)² ordered units. This is a mass count, with no claim of H(n)² disjoint edges. Even excluding diagonals leaves H(n)(H(n)−1). At n = 184020 there are 5437 such primes and the ordered lower bound is 29560969.

Here is an elementary hand proof that H(n)² is not uniformly O(n). For real σ > 1 the absolutely convergent Euler products give

    ζ(σ) / L(σ,χ₄) = (1−2^(−σ))^(−1) ∏_{p ≡ 3 mod 4} (1+p^(−σ))/(1−p^(−σ)).

Here χ₄ is zero on evens and alternates +1,−1 on successive odds. The alternating series gives 0 < L ≤ 1. The left side diverges as σ decreases to 1 by comparison with the harmonic series. If the sum of reciprocals of these primes converged, the product would stay bounded since log((1+x)/(1−x)) ≤ 3x for 0 ≤ x ≤ 1/3. Hence their reciprocal sum diverges. Now take n_j = floor((3/2)^j). Eventually n_(j+1) ≤ √3 n_j. A uniform H(n) ≤ C√n would bound the reciprocal sum on each successive interval by C/√n_j, a summable sequence. Contradiction.

Thus a strategy pairing only equal radical amplitudes or equal amplitude products and charging the residual absolutely cannot reach the target. This does not disprove cancellation between unequal classes. It uses no principal-window bound, RH or GRH.

## 5. Preserve sign in further measurements

For p dividing R, compare B = c_d(R) with U = c_d(R/p). For squarefree d the combination (2(p−1)U − (p−2)B)/p equals B if p is absent and −B if present. These changes reveal prime participation. The sum of absolute coefficients is 3−4/p, greater than two for p ≥ 5. Repeated termwise bounds can be expensive.

A different experiment uses the other endpoint as the tick. For squarefree d,e and g = gcd(d,e), local factors give c_d(e) = μ(d/g)φ(g). Thus

    c_d(e)c_e(d) / φ(g)² = μ(d)μ(e).

The two directional readings represent one ordered term. Keep the gcd layer and subtract its diagonal explicitly before estimating its interaction with other layers. Merely substituting the formula reproduces W exactly. The missing estimate is a signed comparison across the layers.

## Verification boundary

Lean verifies the integer shell telescope and cases, both seven-entry formulas and separation at 30, the 41/55 identities, amplitude divisibility and sign implications for lists encoding odd primes, and the one-prime linear combination. The Fourier derivation, graph construction, divergence argument and reciprocal identity above are hand proofs. Python checks graph counts, all 900 ticks against both integer algorithms, a collision, and nine finite strip cases. The strip check uses exact integer thresholds. Neither enumeration nor the formal local lemmas establish uniform cancellation.
