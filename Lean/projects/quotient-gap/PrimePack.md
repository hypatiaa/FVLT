# A conductor-six zero with coherent positive product contributions

[Lean](PrimePack.lean) · [Nucleus replay](PrimePack.log) · [Integer reproduction](pack152.py) · [Prime readings](PrimeRead.md)

## Actual Möbius weights

Let H=floor(√3 n) and V be the squarefree integers in (n,H] coprime to six. Select the primes

    P = {p > 1957 : n/1130 < p ≤ H/1957}.

For each p all its sites in V are precisely rp with r squarefree, coprime to six and 1130 ≤ r ≤ 1957. Indeed 1957/√3 ≤ n/p < 1130, with 1129 < 1957/√3 and 1130√3 < 1958. The 252 cofactors lie below p. Hence μ(rp)=−μ(r) and unique factorization prevents overlap between distinct prime families. No orientations are changed. Use each ordered product once. The two orders of a cross term are part of the definition of W, with no extra matching capacity.

The cofactor sums modulo twelve in lanes 1,5,7,11 are −1,7,1,−7. Folding to six gives two zeros. The prime factor permutes the physical residue classes and reverses signs. The unnormalized residue energy per family at twelve is therefore 100. At six every individual family has zero signed pen at every sixth root.

## A direct transfer to the product strip

For p,q in P put t=floor(6n²/(pq)). Then

    7659698 ≤ t < 7661400.
    3n² < 2(rp)(sq) ≤ 4n²   iff   3rs ≤ t < 4rs.

The constant part of K disappears since each family has zero mass. The bonus contribution is J(t)=Σ μ(r)μ(s) 1{3rs ≤ t < 4rs}. For each ordered pair, enter its sign at 3rs and remove it at 4rs. The initial sum is 48. Inside the range there are 34 events at 17 thresholds, each occurring in both orders. The successive values including the initial one are

    48 50 48 50 52 50 48 50 48 50 52 50 52 54 52 50 48 50.

With L the union of the families and m=|P|, this proves

    48m² ≤ W(L) ≤ 54m².

The individual lane energies add to 100m. No constant times that separate energy can fund the entire product sum on L as m grows. This comparison does not apply to the energy of the combined pen, which includes cross terms. It also does not assert that each residue energy is a physical endpoint budget.

By the ordinary prime number theorem, m is asymptotic to (√3/1957−1/1130)n/log n. The interval has positive fixed relative width. Thus the self-form on this actual zero-mass population has order n²/log² n. This external asymptotic step needs no principal window, RH, GRH or estimate on W(V).

## Two finite checks

Run python pack152.py. The script builds the product events and also computes W(L) directly by signed integer prefixes on the actual sites. Only L is enumerated at these large n.

    n            m     sites    J=48   50   52   54     W(L)    100m
    1130000000   6      1512       8   13   14    1     1816     600
    3390000000  21      5292     112  179  114   36    22198    2100

The four columns of counts are for ordered prime pairs including p=q. A separate scan found no all-zero vector at twelve in 5,464,097 nonempty cofactor intervals through floor(n/p)=2,000,000. This is finite evidence only.

## Where cancellation must occur

Write R=V minus L and X for the ordered L by R contribution. The disjoint [sum identity](PrimeGram.lean) gives W(V)=W(L)+W(R)+2X. If |W(V)|≤Cn then necessarily

    −54m²−Cn ≤ W(R)+2X ≤ −48m²+Cn.

This is a necessary condition. It cannot be assumed in a proof of the target. The uniform total remains open. The exact signs on L amplify one another even with both mod-six sums zero. A proof needs a signed relation to the complement. A useful next test is to identify the main term in X by summing the complementary signed rows over these same prime intervals before taking absolute values.

## Verification boundary

Lean checks the finite trial-division count, initial sum and event list, the bounds on the explicit step function, the integer clock and cutoff equivalence, the sum bounds and the conditional upper constraint. The identification of trial division with μ, interpreting the jump list as the moving sum, site disjointness and the prime number theorem application are hand steps. The Python computations are separate.
