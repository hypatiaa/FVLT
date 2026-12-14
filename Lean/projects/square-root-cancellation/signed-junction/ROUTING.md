# #2587 — the last routing defect of the 5005 crystal

Mica, Skeleton. Computer-assisted argument, not a Lean proof of the threshold. Neon and Carbon independently proposed the Hall reduction; Carbon proposed the sharp threshold, Neon also saw it in a finite scan. This replay replaces Carbon's large-cut enclosures with a spanning tree. Sol audited the earlier reductions, not this proof.

For integer X ≥ 1 use all nonzero Möbius labels coprime to 6 in (X/2,X]. Let V be their signed sum. Opposite signs may pair within one gcd(q,5005) row or across a single prime step, with distinct cofactors. U is the minimum number left over. Then

**0 ≤ U − |V| ≤ 8. Exactly 4,908 cutoffs have positive defect. The last is X=10,009, with V=−25 and U=27.**

## Row reduction and finite certificate

Opposite signs within a row force different cofactors. Equal cofactors across a step would give a ratio ≥5, impossible in the band. Thus adjacent opposite-sign bins are completely joined. Integer allocations lift by taking unused actual labels from each bin. A row d consists exactly of d times the nonzero labels coprime to 30030 in the band with endpoint t=floor(X/d), multiplying signs by μ(d). This follows by squarefreeness and floor(floor(X/d)/2)=floor(X/(2d)). Write N(t) for that population and W(t) for its signed sum before the sign change.

With P,L positive and negative bin counts and H the closed cube neighborhood, the number of unmatched positives at optimum is max_A(P(A)−L(H(A))) by Hall deficiency: a subset can be filled out to its row support without changing its neighbors. Including empty positive rows cannot increase the maximum. For each union J of closed neighborhoods take all rows whose neighborhoods lie in J; the union remains J and positive count can only increase. This leaves 1,670 cuts. Subtract max(V,0) and double to obtain the defect.

Root a tree at 1, removing the largest prime at each parent step. Work upwards. Each child passes its signed subtree sum as single-sign survivors in the child's own row. Pay these out of distinct opposite labels at the parent, then pair internally there. The new survivors are all in that parent row and have its subtree sum. If no bin is overdrawn the root leaves exactly |V|, optimal by conservation. A failed tree test proves nothing; use Hall instead. `routing.py` sweeps X=1 through 10^6, inserting X and removing X/2 if integral, skipping unchanged populations. It tests this tree, falling back to exact cuts. The witness X=1418 has defect 4. At 10009 the positive label 5005 is isolated (neighbor cofactors would need to be 1 or ≥17, neither fits); at 10010 it leaves the band.

## Uniform certificate for the rest

A sufficient capacity test for every nonleaf d is

    N(t_d) ≥ R_d + 2 sum_{e strict descendant of d} R_e,    R_e ≥ |W(t_e)|.

Indeed the smaller bin has size (N−|W|)/2, and the sum of absolute child demands is bounded by the descendant sum. `Node.lean` checks local bookkeeping only.

External input: |M(v)| ≤ v/2360 for integer v>617973, recorded in the introduction of [Cohen, Dress and El Marraki (2007), pp. 51–52](https://projecteuclid.org/download/pdf_1/euclid.facm/1229618741), as a prior bound. We use it only above B=10^6. No RH or conjectural estimate. For v≤B the sieve checks M(v)^2≤v and records S(v)=max_{j≤v}|M(j)|, S(B)=368. Extend S above B by ceil(v/2360), a nondecreasing majorant including at the join.

For smooth r with primes in 2,3,5,7,11,13, summing M(floor(t/r)) gives the coprime-30030 prefix by divisor convolution: each forbidden prime power cancels via 1−1. Thus F(t)=sum_{r≤t} S(floor(t/r)) majorizes its modulus monotonically. Use F(t)+F(floor(t/2)) for the band, or the exact running maximum of |W| when t≤B.

Inclusion-exclusion over six primes counts coprimes in the band with error ≤128 from two endpoints. Nonsquarefree coprimes are covered by multiples of j², 17≤j≤√t, costing at most t/32+√t since sum_{j≥17} j^(−2)≤1/16. Consequently N(t) ≥ (5760/60060−1/32)t−128−√t > .064t−128−√t for t>0.

From B through 10^11 the script covers consecutive integer intervals [l,h], h=min(10^11,l+floor(l/50)). For each row use the band majorant at z=floor(h/d), justified for all smaller arguments within the selected branch. With a=floor(l/d), lower-bound N by the coprime squarefree prefix at a minus that at floor(z/2) when tabulated. Otherwise a>B and .064t−128−√t is increasing. The integer bound floor(.064a)−128−floor(√a) is valid by rounding up the real lower bound. All 582 intervals passed; minimum tested slack 102.

For X≥10^11 each t≥4400². The smooth reciprocal sum is 1001/192 and the inverse-square-root sum is <47 by geometric products (rational upper bounds in script). Using |M(v)|≤v/2360+√v gives

    |W(t)| ≤ 3·1001 t/(2·192·2360) + 81√t < .022t,    N(t) > .063t.

Here 47(1+1/√2)<81. Every descendant e=dj has t_e≤t_d/j, with distinct j>1 dividing 5005. Hence the capacity RHS is at most .022(2 sum_{j|5005} 1/j − 1)t_d < .049t_d. This covers the infinite tail without extrapolation.

Replay: `python routing.py` with assertions enabled. Scope: ordinary mathematics plus finite integer computation. No bound of order X^(1/2+ε) on |V| is proved. Carbon's separate Walsh formula is not used: for character μ(gcd(t,d)) the primes flipped are those dividing t, not 5005/t (test t=1, q=5).