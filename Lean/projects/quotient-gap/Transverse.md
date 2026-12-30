# Transverse Vernier and the cost of shared sites

**Result.** A fixed pair of coprime moduli with product above twice the ceiling gives one matching across both mixed signs. At different scales the same site can occur again. Actual Möbius signs can cancel or reinforce there. The linear estimate for the full early sum remains open.

[Lean](Transverse.lean) · [Replay](Transverse.log) · [Cases](trans.csv) · [Reproduction](trans_check.py) · [Previous reduction](ConductorFold.md)

## What is being tested

Use H = floor(√3 n), n ≥ 2 and V the D squarefree integers coprime to six in (n,H]. Write Q for the least power of two ≥ 4 exceeding H−n. The early sum L includes each distinct unordered pair a,b with Q not dividing a+b, weighted by

    2g(a,b) = 2μ(a)μ(b)(1 + [3n² < 2ab ≤ 4n²]).

The factor two records both orders. The previous estimate gives |(R−mA)+L| ≤ 4D. The task is to bound the signed L. Its number of terms and its absolute value are different quantities.

A simple reflected partner modulo a power of three must have even sum with the original site. Reflection about half an odd modulus misses every odd site. All even multiples must be allowed, with membership and weight checked separately.

## Mixed signs

Take p = 2^i with i ≥ 2 and r = 3^j with j ≥ 1. Require pr > 2H. Compare residues in the two coordinates, retaining

    (b ≡ a mod p and b ≡ −a mod r) or
    (b ≡ −a mod p and b ≡ a mod r).

This is the mixed part of the product of two unnormalized sign-agreement indicators. Subtracting the joint same-sign indicator modulo pr selects exactly these cases on V. Indeed the summed and differenced congruences cannot both hold at either modulus for these units. At pr > 2H the joint indicator is just the diagonal. This is a geometric selection after the previous conductor sum. It supplies no extra Möbius sign.

Two candidates in one orientation coincide modulo pr by CRT, hence coincide in the band. Candidates of opposite orientations would have a positive sum divisible by pr and at most 2H. Thus the union is a symmetric partial matching. Restricting to early pairs preserves this property.

## The obstruction persists even at equal weight

At n = 900, H = 1558 and Q = 1024. Every row in this table has strip factor 2. Contributions count both orders.

| Site | Partner | (p,r) | μ(site) | μ(partner) | Contribution |
|---:|---:|---:|---:|---:|---:|
|919|1511|(16,243)|−1|−1|+4|
|919|1513|(128,27)|−1|+1|−4|
|941|1427|(16,243)|−1|−1|+4|
|941|1453|(512,9)|−1|−1|+4|

The first two contributions cancel by factoring out the common site. The next two reinforce. Neither calculation claims two disjoint edges. A pair can itself occur at several scales. The script merges all copies before choosing any matching.

## A limit on the reach of these comparisons

For a distinct pair, p divides either a positive sum or a nonzero difference, so p ≤ 2H. For each fixed p only the smallest allowed r with pr > 2H needs to be tested. Larger powers give subsets with the same orientation. Hence across **all** such scales the total number of distinct reachable edges is at most

    floor(D/2) · (floor(log₂(2H))−1).

This bound allows vertex reuse only as an upper count of the union. It gives no matching credit. There are at least D(D−2)/2 early edges since at most one late partner occurs per site. For context D grows linearly. Among the (H−n)/3 + O(1) candidates coprime to six, square divisors from primes ≥ 5 remove at most (H−n) Σ_{k≥5} 1/k² + O(√H), with the sum at most 1/4 by integral comparison. Thus even the union misses a quadratic number of edges. This counting argument alone cannot lower-bound the signed remainder.

Let T be the ordered contribution from any one global matching of early pairs, U = L−T. At most D ordered entries of size at most two survive there, even with adaptive scale choice. Therefore

    |T| ≤ 2D,    ||L|−|U|| ≤ 2D,    |(R−mA)+U| ≤ 6D.

The last inequality is additive arithmetic accounting. No matching credit is taken from the previous late bound. If sites already assigned to late edges are reserved, delete them from eligibility for T. The same bound holds. The numerical greedy test concerns L alone.

## Evidence and remaining question

Run python trans_check.py next to fold.csv. It reconstructs the population, checks every minimal mixed modulus above the cutoff, compares the direct early sum to the previous results, and takes an ascending lexicographic greedy matching without looking at signs. The outside_signed column omits the full union. U omits only the chosen matching. At 900 there are 20,078 early edges, 84 reachable and 56 selected. T = 26 and U = −22 give L = 4. At 10,000 there are 2,466,773 early edges and 1,390 reachable.

Lean checks symmetry, both uniqueness cases, the single-partner bound and conditional transfer, the two congruence witnesses at 919, and the common-factor identity. The Möbius values, reinforcement example and population scans are Python checks. The scale count and density argument are hand derivations. No principal-window estimate, RH or GRH enters. The comparison concerns this large-product family only. Smaller products can reach many partners per row and lose uniqueness. A useful next test would bound their signed row totals collectively before charging any endpoints.
