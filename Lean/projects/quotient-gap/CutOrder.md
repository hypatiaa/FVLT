# A mixed cascade has three conserved signed totals during its free part

[Lean](CutOrder.lean) · [Nucleus log](CutOrder.log) · [Replay](order144.py) · [Pure cascade](CutCore.md) · [Local pass](OmegaLocal.md)

Fix the original band of squarefree integers prime to six in (n,√3 n]. K(x,y)=1+[3n²<2xy≤4n²]. A free pair must sum to 3 against **all** current rows, including its own two endpoints. For signed removal use two disjoint such pairs of opposite polarities, as in [CutTwin](CutTwin.md). A single pair only counts capacity. Paid means an ordinary deletion, with no assumed minimum signed price.

## Order and the diagonal

Removing a future survivor earlier cannot invalidate any previous complementary test on remaining rows. By induction every mixed history with p ordinary endpoint deletions leading from V to U admits a set T ⊆ V of size |V|−p from which pure deletion reaches U. Lean proves prune and reorder for single ordinary deletions, even without restricting their signs or distances. The proof moves the actual deleted endpoints. This is a reordering of a fixed schedule, not a claim that rerunning an adaptive matching rule will select it. A chosen ordinary pair stays disjoint and meets its original distance and level conditions. Costs at intermediate steps need not be unchanged.

For x≤y, K(x,x)≤K(x,y)≤K(y,y) need not hold because the strip has two edges. Instead use x²≤xy≤y². If both squares were in the strip then the product would also be inside, contradicting complementarity. The two diagonal entries must agree by symmetry. Hence both are 1 and the product has weight 2. The three zones are

    low       2x² ≤ 3n²
    middle    3n² < 2x² ≤ 4n²
    high      4n² < 2x².

Every free pair has exactly one low and one high site. For arbitrary constant weights on these three zones the pair reads low plus high. Thus a signed quartet preserves all three signed masses separately. In particular even the complete middle support is unchanged by the free steps. This statement uses no extreme-row hypothesis.

## Capacity, independently of deletion order

Write L(V) for the low sites. Lean proves

    p + |U| ≥ |V| − 2|L(V)|.

Using the elementary density estimate in [CutCore](CutCore.md), a hand consequence on the full band is

    (p+|U|)/|V| ≥ 1 − 2(√(3/2)−1)/(√3−1) − O(1/√n)
                 = 0.3859855926… − O(1/√n).

Therefore reducing to o(n) sites requires linearly many ordinary endpoints. If instead p=o(n), the stronger pure floor of 0.9188566201…−o(1) survives. Indeed the reordered T has uniformly o(n) discrepancy from the original counts, so its extremes still tend to 1 and √3 on the scaled axis, its maximal scaled gap is o(1), and the strict anchor margins and shape in CutCore persist. The same candidate interval argument applies to T. These limiting steps are hand arguments.

## Integer replay and the Fourier test

Run python -B order144.py next to cut142.py and omegaLocal.py. This reuses their original definitions and runs the examples in cut142 on import with output suppressed. At radii 6 through 768 doubling, take the previous disjoint local pass followed by exact signed quartets. Then delete all ordinary endpoints first and replay each recorded quartet batch, checking the current threshold ranks, disjointness, final support, W and masses. T is the support directly after the reordered ordinary deletions.

    n       sites   paid    free   final   lower bound on paid+final   W(T)=W(U)
    900       201    190       0      11           77                     181
    2000      447    440       0       7          177                      61
    5000     1117   1098       0      19          429                     −54
    10000    2222   2126      16      80          864                    1092
    100000  22254  21348     232     674         8594                   13481

At 100000 the three signed totals on T and U are (49,−63,74). The sum of unnormalized squared magnitudes over primitive physical-site frequencies changes as follows, by exact integer residue sums and divisor subtraction.

    conductor      3      6      12     24      48      96
    T           2286   2286     604   3560   16160   16704
    U           1854   1854     100    944   11152    7392

The first two energies agree within each row by [odd-site locking](LogContrast.md). These energies can fall while the objective stays fixed. This does not rule out signed phase relations, and the samples are distinct from the ranked product clock.

## Remaining issue

As in the [positivity comparison](WeilMasks.md), price must be evaluated on the signed form. A count of ordinary endpoints cannot substitute for a bound on their aggregate signed effect. Even a linear number of fixed-radius removals in one disjoint pass can have linear total cost by OmegaLocal. Free quartet eliminations conserve the three signed totals but do not control their magnitudes. The uniform bound for W remains open, independently of the principal window, the original bound, RH and GRH.
