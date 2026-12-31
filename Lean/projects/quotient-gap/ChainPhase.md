# Farey chains and the second Vernier reading

[Lean](ChainPhase.lean) · [Kernel replay](ChainPhase.log) · [Integer enumeration](chain126.py) · [Lift](FareyRank.md)

Use the full band of squarefree integers coprime to 6 in (n,√3 n]. Write M for its zero-extended Möbius row. Zero extension means known exclusion. A missing measurement cannot be treated as zero.

For the ordered contact a→b with h=b−a, take the outer readings L=M(a−h), R=M(b+h). At fixed gcd g the reduced sites x=a/g and y=b/g carry a determinant-one edge r/x → s/y. The only possible successor site is b+h by the odd progression lemma. Conversely if present, (2s−r)/(2y−x) gives the successor. The denominator exceeds one since g divides the new site and g≤a/2<n. The determinant gives coprimality. Reflection handles the predecessor.

A three-site progression of units modulo six forces 6 to divide h. The step phase exp(π i s h) at s=2/3 therefore locks. Same-class isolated pairs also lock. For the outer rows dephase at the left site to obtain L+R exp(π i 3h s). The two settings 2/3 and 2/3+1/(3h) give U=L+R and D=L−R. Thus (U²+D²)/2 counts occupied outer sites exactly.

At n=900 the edges 937→949 and 967→979 have step 12, gcd 1, residue 1, signs (−,+) and weight 1. The first has outer values (0,0), the second (+1,−1). Both give U=0. The second measurement separates them. Any frequency change applied to the step alone gives identical responses.

## Does the chain mass offset the rest?

The table partitions the ordered sum with weight 1 plus the bonus for 3n²<2ab≤4n². Masked counts are a subset of longer-chain ordered edges.

n | diagonal | opposite classes | same-class isolated | longer chains | W | masked count
---|---:|---:|---:|---:|---:|---:
40 | 11 | 16 | 8 | 4 | 39 | 2
900 | 254 | 100 | 40 | −140 | 254 | 2806
2000 | 562 | 32 | −302 | −40 | 252 | 13764

At 2000 the longer chains reinforce the other off-diagonal terms. The identity at 900 cannot be imposed at every scale. For each grouping below sum signed off-diagonal terms inside each group, then take absolute values and sum.

n | gcd alone | absolute step alone | joint gcd and absolute step | absolute combined
---|---:|---:|---:|---:
40 | 28 | 44 | 44 | 28
900 | 852 | 5744 | 6896 | 0
2000 | 2470 | 19862 | 24454 | 310

Grouping solely by gcd preserves cancellation across steps. These finite values establish no growth law. Every ordered pair contributes once. Reading a neighboring site for classification does not supply a fresh endpoint for a matching. No disjoint payment or uniform estimate follows.

Lean checks the conditional successor equivalence, residue lock, offset arithmetic, energy and zero test, and square expansion. The phase interpretation and application to the band above are hand deductions. Python checks the table against the lifted graph. No RH, GRH, principal window or assumed W estimate enters.
