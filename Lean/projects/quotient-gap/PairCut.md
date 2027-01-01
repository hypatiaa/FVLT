# Complementary pairs with a power cutoff

[PrimeLift](PrimeLift.md) · [PrimeOverlap](PrimeOverlap.md) · [HitGrid](HitGrid.md) · [Lean](PairCut.lean) · [Replay](PairCut.log) · [Integer experiment](pair214.py) · [Table](pair214.csv)

**Hand theorem.** The running maximum of a signed sum over four different physical sites with two designated pair restrictions is comparable to the running fourth moment. The restriction excludes common primes above H^(3/8) inside each designated pair. The previous large-prime graph used a cutoff of order H/log H on all six edges and an owner restriction. This is a different test. All four cross-pair contacts stay unrestricted. No additional matching capacity, principal window, RH, GRH or stochastic model enters. The uniform signed estimate remains open.

## Exact identities

Use the real windows of [PrimeDilate](PrimeDilate.md) with 2≤X≤Y, 1≤H≤X^(2/3), X≤y≤√3 X−H, measure dy/X, empty domains allowed. The sites are the supported squarefree integers coprime to six in (y,y+H], f(x)=μ(x), S=Σ f(x). Brackets and norms use the indicated measure. Set α=3/8. Call a pair admissible when the sites differ and their gcd has no prime exceeding H^α. Let a(x,z)=f(x)f(z) on admissible pairs, zero elsewhere. Write r(x)=Σ_z a(x,z), G=Σ_x r(x), and

    D = Σ_{x,z,u,v all distinct} a(x,z)a(u,v)
      = G² − 4Σ r(x)² + 2Σ_{x,z} a(x,z)².

Indeed for an admissible first pair the remaining signed sum is G−2r(x)−2r(z)+2a(x,z). The two orders of the same edge account for the last term. Ordered tuples test interference, never a simultaneous allocation of endpoints. D can be negative.

Let P consist of primes 5≤p≤H above H^α and L of products pq≤H with p<q in P. Put S_d=Σ_{d|x} f(x), N_d=Σ_{d|x} 1 and N the site count. For distinct sites all common divisors divide their nonzero difference of size at most H. Three qualifying primes have product greater than H. Hence exactly

    S² = G + J + A − C,
    J = N − Σ_P N_p + Σ_L N_d,   A = Σ_P S_p²,   C = Σ_L S_d².

The subtracted square C corrects two-prime overlaps. Diagonal sites may carry arbitrarily many primes and are handled separately in J. The zero-frequency prime rows here are the prime-reversed Fourier rows of PrimeDilate divided by log p. The pq rows reverse twice. No claim is made for other frequencies.

## Lossless running comparison

Let B=max(1,sup ||S||₄/√H) over this domain up to Y, and E=max(1,sup ⟨D⟩/H²) over the same domain. Then

    B⁴ ≍ E

with absolute constants, even if both grow. This is another formulation of the open estimate in PrimeLift. Distinct prime labels in that report need not belong to distinct sites. The bridge here goes through S, not a termwise identification.

By partial summation of Σ_{p≤t} log(p)/p=log t+O(1) proved in PrimeDilate,

    Σ_P 1/p = log(1/α)+O(1/log H) as H→∞,    Σ_L 1/d ≤ (Σ_P 1/p)²/2.

Thus |J|≪H by N_d≤2H/d. For bounded H the constants can be enlarged. For sufficiently large X, all child scales X/d for d≤H are ≥2 and their translated domains with width H/d are legal, with the same measure. For p in P use the p-free telescoping identity of PrimeDilate. Because p³>H there are at most two full terms and one final sum of width below one. For d=pq in L, d times either of p or q exceeds H. In the child sum imposing both coprimality conditions thus costs at most two sites. Consequently

    ||S_p||₄ ≤ B √(H/p) (1+1/√p) + 1,
    ||S_d||₄ ≤ B √(H/d) + 2   (d in L).

These also imply ||A||₂+||C||₂≪B²H and ||G||₂≪B²H. Bounded X is absorbed directly. For sequences with H,B tending to infinity, the first bound gives

    ||A||₂/(B² H) ≤ (1+H^(−α/2)+1/B)² Σ_P 1/p = log(8/3)+o(1) or less.

## Why disjointness is affordable

Use the joint L² norm with counting measure over sites inside each window and dy/X over starts. The row formula is

    f(x) r(x) = S−f(x) − Σ_{p|x, p in P} (S_p−f(x)) + Σ_{d|x, d in L} (S_d−f(x)).

Each divisor term has joint norm at most √(2H/d)(||S_d||₂+1) ≪ BH/d. This follows by counting multiples before summing over divisors. No pointwise bound on the number of prime factors of a site is needed. The leading term costs O(BH), so the triangle inequality gives

    ⟨Σ r(x)²⟩ ≪ B² H²,    |⟨D⟩−||G||₂²| ≪ B² H².

This proves E≪B⁴. Conversely if B⁴/E is unbounded choose cutoffs along which it diverges and windows attaining the B supremum within vanishing relative error. Then H,B tend to infinity and ||G||₂/(B²H) tends to zero by the last display. Pointwise S²≤|G|+|J|+A because C≥0. Taking L² norms and dividing by B²H forces

    1 ≤ log(8/3) < 0.99,

a contradiction. The one-sided bound on the signed average suffices. No absolute value of D was assumed. More generally the argument works for every fixed 1/e<α<1 with constants depending on α. At 1/e the displayed coefficient reaches one, so this proof gives no strict margin there. It gives no lower bound demonstrating failure of the actual arithmetic at smaller cutoffs.

A uniform bound for E would give the HitGrid fourth moment and then p(h)h² ≪ n by the existing shifted disjoint-cell argument. The actual unconditional gain is a lower power cutoff on two edges and a quadratic-in-B collision cost compared with quartic moment scale. No improved unconditional order for p(h), W₀ or W(g) follows. Next test whether averaging the three pairings with their signed corrections can expose a quantitative estimate for E. Mere relabeling gives the same sum, so any gain must use a genuinely different arithmetic weight.

## Evidence

Lean on Nucleus checks the triple cutoff, multiplicity count, signed inequality, finite row algebra given row and column sums, scalar normalization, log margin and limiting contradiction. The arithmetic expansion, norm bounds and supremum transfer are hand proofs.

Run python pair214.py > pair214.csv. The six scales and two starts use actual signs and two permutations preserving support and total sign. The program checks the prime and double-prime identities with integer arithmetic and tests the actual cofactor rule. It independently enumerates all ordered disjoint quadruples in 21 small cases. At X=524288,H=6501, shift zero, 18 ordered contacts have two qualifying primes. Actual D is 5924768 and at shift 3250 it is −3043008. These are individual windows, not estimates of the integral. The correction column is G²−D. No control is used as a Möbius recurrence.
