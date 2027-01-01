# Short runs, semiprime siblings and large prime gaps

[Previous reduction](ParentMix.md) · [Lean](SiblingGap.lean) · [Nucleus replay](SiblingGap.log) · [Python](sibling204.py) · [Table](sibling204.csv)

**Partial theorem.** A sublinear bound holds for the uncovered repeated-semiprime contribution, even when its positive part is taken separately for every parent. This is an arithmetic estimate for one part of the expansion. The full linear hit-energy bound remains open.

## Setup

For integer n ≥ 9 write r=√n, h=ceil(cuberoot n), H=h² and T=floor(√3 n). On (n,T] walk μ(x) on sites coprime to six and zero elsewhere. Reset on reaching ±h. Count each hit in the run it closes. Long completed runs of length at least H cost at most the sum of their lengths. Consider the short completed runs I=(a,b], L=b−a<H. In fact the estimate below works for any disjoint such intervals, with no hypothesis about their selection.

Assign each occupied x to m=x/q where q is its least prime. By ParentMix.spacing composite parents occur only once on a short run. Let P count prime sites (parent 1), c_m count children of each prime parent m, B=Σ c_m count all semiprimes and U be the signed sum on composite parents. Thus S=B−P+U. Let

    E = Σ_m c_m(c_m−1)
    A = Σ_m c_m min(c_m−1,P)       (sum over c_m ≥ 1)
    F = E−A = Σ_m c_m max(c_m−1−P,0).

Here E counts ordered distinct siblings. The expansion of S² includes −2PB from prime versus semiprime. We take only −A from one orientation −PB. Since A≤PB, the other orientation stays intact. No favorable parent can conceal the positive excess of another.

## Uniform estimate by a large-gap argument

For every ε>0,

    Σ_short F ≪_ε n^(23/30+ε).

Each prime parent m satisfies m>r since q<m and qm>n. Its children are separated by at least 2m as all q are odd. Hence 2r(c_m−1)≤L. If F>0 then integrality gives some c_m≥P+2, forcing L≥2r(P+1).

Partition the real interval (a,b] by the consecutive prime gaps (t,t′] it intersects in positive length. There are at most P+1 pieces. Let G be the total intersection length from gaps t′−t≥√t. Every other piece has length below √T≤3^(1/4)r<3r/2. Consequently

    L ≤ G + (3r/2)(P+1).

Whenever F>0 this forces L≤4G. Since B≤L, we have

    2r F ≤ 2r E ≤ LB ≤ L² ≤ 4HG   (when F>0).

Thus rF≤2HG in all cases. Even when a gap spans several runs only the disjoint intersection lengths count. The left end t of every contributing gap is at most T, including a gap extending past T. By [Heath-Brown, The Differences Between Consecutive Primes V, Theorem 1, p. 1](https://arxiv.org/pdf/1906.09555#page=1),

    Σ_short G ≤ Σ_{t prime ≤ T, nextprime(t)−t ≥ √t} (nextprime(t)−t)
              ≪_ε n^(3/5+ε).

Multiplication by 2H/r ≪ n^(1/6) proves the result. In particular choose ε<7/30. Also the entire lengths of runs with F>0 sum to O_ε(n^(3/5+ε)). Each such run has length at least 2r, so their count is O_ε(n^(1/10+ε)) and even their full hit energy is O_ε(n^(23/30+ε)). This last deduction uses disjoint lengths, independently of the correlation expansion.

No original cancellation bound, principal window estimate, RH, GRH, or distribution of stopping times enters. The published prime-gap theorem is an external unconditional input. This is a hand proof with a formal finite core.

## What is still unpaid

The signed expansion can be kept exact. Put

    V = P² − (2PB−A) + (B²−E) + 2(B−P)U + U².
    S² = F + V.

The short-run total of V still needs an independent one-sided O(n) upper bound. This is an equivalent remaining obligation up to the proved sublinear term and the long-run budget. The estimate on F cannot be fed back as a bound for V. In particular B²−E retains contributions between distinct semiprime parents as well as the semiprime site diagonal. A large negative term cannot be discarded twice.

Each physical site has one run and one parent. The algebra partitions ordered products, not a matching. For each semiprime child at most min(c_m−1,P) distinct prime cross-products in one orientation are used, and different children give distinct ordered products. No physical matching capacity is asserted or used. The alternative exceptional-run count above uses no products at all. Do not combine these arguments as separate credits.

## Unsigned comparison

For disjoint runs of length at most Y≤H, Σ E ≪ Y√n/log² n. Indeed a repeated prime parent satisfies r<m≤Y/2. It has O(n/(m log n)) children in the entire band by prime counting since n/m ≫ n^(1/3). Each contributes at most Y/(2m) other children in its run. Summing by dyadic intervals and π(x)≪x/log x gives Σ_{m prime >r} 1/m² ≪ 1/(r log r). This proves the comparison. [Montgomery–Vaughan, The large sieve, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3) also supplies an interval upper bound at modulus one. At Y=H the comparison permits order n^(7/6)/log² n. The new bound applies to the signed excess F, not to E alone.

## Verification and controls

Nucleus Lean 4.35 and leanchecker verified eight declarations. SiblingGap.excess, cost and localBound give the integer threshold and local estimate. clipped restricts to the families with positive excess. combined sums an input budget over finite cuts. exceptional checks the full per-run hit charge rH at most 2HG given an offending count. split and reserved check the expansion with PB and with the clipped allocation A. Construction of the prime intervals, analytic theorem and asymptotic deductions are outside Lean.

Run python sibling204.py with NumPy and redirect standard output to sibling204.csv. The table lists every short completed run at the ten cutoffs in the script, including noncubes. R counts children in repeated prime-parent families. The excess column clips E−PR after summation, while clipped evaluates F family by family. All 19 short runs had F=0. At n=8,000,000 the two runs have E=364 and 54. No sampled run tests a positive arithmetic exception. Sage 10.9 on Nucleus reproduced L,P,B,E for all seven short runs at 1000, 64000 and 512000 by directly counting prime factors. The FVLT checksum −69 is for the separate interval (32000,64000].

A synthetic check of the exceptional branch uses L=30, r=10, P=0, one c=2 and G=30. Here F=2. This checks the finite hypotheses only. Removing integrality would allow P=1/2, c=2, L=20, r=10 and G=0, contradicting the implication F>0 ⇒ L≤4G.

Next separate the signed contributions to V on nonexceptional runs without reusing A. A bound that drops the interaction with U must account for its cost.
