# Farey triangles and signed-bin refinement

[Earlier signed-bin results](../ratio-refinement/SIGNED.md) · [Finite comparisons](results.csv) · [Masked predictions and observations](predictions.csv)

## Exact geometry

For a Farey edge a/b < c/d with bc = ad + 1, insert the mediant (a+c)/(b+d). Its denominators give three rooms gcd(N,b), gcd(N,d) and gcd(N,b+d). For N = 720720, the example 37/63 < 84/143 < 47/80 attains the minimum possible denominator sum 143. The unordered endpoint denominators are unique at the minimum. The determinant along the associated fan counts separation in steps.

## Transferring a feature to a different partition

The numerical test uses 32 equal dyadic intervals. They are not the edges of that Farey triangle. For a survivor 0 < a ≤ c write i = min(31, floor(32a/c)), r = |64a − (2i+1)c| and d = r/gcd(a,c). The determinant distance d uses the reduced row. The depth score B for a parent sums c times the number of prime factors of gcd(d,720720), counting multiplicity. Give d = 0 zero weight. Compare A = Σc and R = Σr. Break ties by larger R and then smaller i.

Each policy refines eight parents from resolution 64 to 128 with band height 4. The masked target was final width. The rule was chosen before reveal. Numeric predictions also had access to initial widths and rounded residual shares, which are absent from B. The 900 and 720 comparisons are exploratory. The retrospective best eight use revealed gains and cannot be assumed available for the same cost.

| Cutoff | Cap | Depth bill | Depth width | Residual width | Best eight width |
|---:|---:|---:|---:|---:|---:|
| 832,976,219 | 28,861 | 21,725 | 23,258 | 22,932 | 22,932 |
| 927,413,503 | 30,453 | 22,827 | 24,756 | 24,470 | 24,446 |
| 1,013,725,691 | 31,839 | 24,451 | 25,534 | 25,336 | 25,336 |
| 1,123,054,729 | 33,512 | 26,033 | 37,362 | 37,346 | 37,330 |
| 1,259,813,371 | 35,493 | 23,163 | 29,996 | 29,652 | 29,470 |
| 1,437,158,093 | 37,909 | 30,297 | 38,760 | 38,760 | 38,760 |

Each policy separately charges two scans over n survivors, 64 score words, one mask word and four words per occupied group g. The bill is 2n + 65 + 4g. Both width and bill must separately fit floor(√x). This accounting excludes input generation, runtime, temporary space and validation. The comparison run computed all alternatives.

## Post-reveal selection minima

The comparison keeps parent groups separate so the measured gains add. On the two misses the threshold bound applies to every choice on the supplied 32-entry gain lists in [Budget.lean](Budget.lean). The threshold is 974 on the first and 1,258 on the second. Even the best eight cannot meet either width cap. Python then searched longer prefixes.

| Cutoff | Minimum count | Depth width | Depth bill | Residual width | Residual bill |
|---:|---:|---:|---:|---:|---:|
| 1,123,054,729 | 12 | 33,336 | 26,581 | 33,270 | 26,597 |
| 1,437,158,093 | 9 | 37,792 | 30,477 | 37,600 | 30,489 |

These counts depend on the supplied additive gains and specific partition. They were not predicted in advance. Lean proves the lower bounds and checks the supplied depth-prefix inequalities. It does not generate the arithmetic stream, compute those prefixes, certify the masking procedure or establish any uniform cancellation bound.

## Verification and atlas readings

Each module compiles independently with `lean +leanprover/lean4:v4.35.0 FILE.lean`. The logs include source digests and the axiom queries in each file. No independent kernel replay is claimed.

### A Farey edge gives two more

If bc = ad + 1, inserting (a+c)/(b+d) between a/b and c/d preserves determinant one on both sides. The three denominators b, d and b+d are pairwise coprime. This is an actual mediant construction.

[Lean · triangle](Farey.lean) · [Compiler log](Farey.log)

### When three rooms cover an atom

The room of denominator b is gcd(N,b). For coprime b and d, the three room sizes multiply to N exactly when N divides bd(b+d). For example, denominators 9, 16 and 25 cover 900 and 720, but the product of their room sizes for 720720 is only 720.

[Lean · complete](Farey.lean) · [Compiler log](Farey.log)

### The unique denominator pair at 143

The edge 37/63 to 47/80 has mediant 84/143. The three denominators multiply to 720720. Coverage forces 4N ≤ (b+d)³, hence b+d ≥ 143 here. At equality in the minimum sum, only 63 and 80 work up to order. Uniqueness concerns denominators.

[Lean · unique143](Farey.lean) · [Compiler log](Farey.log)

### Fan separation determines depth

In a determinant-one fan, entries at positions s and s+k have determinant k. Their room is gcd(N,k). A prime power occurs in that room precisely when it divides both N and k. Taking k equal to any divisor of N realizes that divisor. This statement precedes any helix twist.

[Lean · depth](Farey.lean) · [Compiler log](Farey.log)

### Equal rooms can give opposite results

Change to fixed dyadic ratio bins. For 5/319 and 9/319 the denominator is 319 and both primitive determinant rooms are 1. Refining from 64 to 128 changes singleton widths from 0 to 14 and from 24 to 8. These abstract examples do not establish that either row occurs in the arithmetic stream.

[Lean · noRule](Gap.lean) · [Compiler log](Gap.log)

### Depth versus residual on six cutoffs

Selecting eight of 32 dyadic parents by depth meets both caps on four of six supplied cases. Ranking by total absolute residual gives smaller widths five times and ties once. The dyadic bins are not a mediant partition. The supplied numbers leave uniform estimates open.

[Lean · result](Trial.lean) · [Compiler log](Trial.log)

### Limit what any selection can save

For any signed list of gains and threshold t, a selection of k entries saves at most kt plus the sum of all positive excesses over t. The bound applies to additive gains. Computing the gain of every parent before choosing would require extra work.

[Lean · estimate](Budget.lean) · [Compiler log](Budget.log)

### At least twelve parents on the first miss

At 1,123,054,729 the supplied gains cannot reduce the starting width 48,008 to 33,512 using eleven or fewer parents. After reveal a depth prefix of twelve gives width 33,336 and bill 26,581. Lean checks the lower limit on the supplied list. Python finds the prefix.

[Lean · need12](Budget.lean) · [Compiler log](Budget.log)

### At least nine parents on the second miss

At 1,437,158,093 the supplied gains cannot reduce width 52,244 to 37,909 with eight or fewer parents. After reveal a depth prefix of nine gives width 37,792 and bill 30,477. These minima depend on the supplied gains and the fixed refinement choices.

[Lean · need9](Budget.lean) · [Compiler log](Budget.log)

