# Successive averaging on the signed population

[Lean](PairCascade.lean) · [Integer audit](cascade_check.py) · [Cases](cascade.csv) · [First exchange](Boundary34.md) · [Second exchange](SecondSwap.md)

**Result.** The ordered three-list algorithm has a uniform cost bound per scale. A uniform linear total for the actual Möbius weights remains open. No principal-window estimate, RH or GRH enters the argument.

## Population and disjoint accounting

V consists of the D squarefree units modulo six in (n, floor(√3 n)]. Let K(d,e)=1+[3n²<2de≤4n²]. Start with f₀=μ on V. Write Wⱼ=⟨fⱼ,Kfⱼ⟩. Use the increasing lists of lower partners, upper partners and singles from |4a−3b|=1. The first exchange supplies labels only. Its links receive no matching credit.

At depth j, each live block has b=2^j original sites of one sign. Blocks on one list have disjoint ordered spans, possibly with retired sites inside. Retire an odd leftover if necessary and pair consecutive remaining blocks on that list. Equal signs carry both blocks forward as one ordered block. Opposite signs retire both. This realizes averaging on paired blocks by retaining their sites at unit weight or zeroing them. Retired tails leave the live form immediately. Their interactions are included in the change, unlike the fixed tails in the single-step experiment. After the lists empty Wₘ=0.

Each site retires once. A surviving block is carried intact and receives no cancellation credit for the merge. With r=fⱼ−fⱼ₊₁,

    Δⱼ = Wⱼ−Wⱼ₊₁ = ⟨r,Kfⱼ⟩ + ⟨fⱼ₊₁,Kr⟩.

The first term charges departing rows, the second only surviving rows against departing columns. Thus every original ordered product is charged exactly at the earlier retirement of its endpoints, including ties. This partitions the quadratic sum. It does not assert a perfect matching of all original endpoints.

Two rules for odd lists are tested. The last-block rule preserves the first ordering of the second exchange. The majority rule removes the first majority sign in a one-based odd position. Such a position exists by counting. This leaves even segments on both sides. The rule is allowed to change the second exchange and need not commute with the first. For block-sign sum s, tail t and next sum u, s=t+2u. The majority rule gives |s|=|t|+2|u|. Telescoping with dyadic weights shows total tail sites on that list equal its original absolute sign imbalance, the minimum possible when other retirements are opposite. This controls tail count alone.

## Hand bound for the sharp cuts

Let Nⱼ count live blocks over all three lists, M=bNⱼ and Eⱼ=b²Nⱼ. For either input g=fⱼ or fⱼ₊₁, the reading Kg has magnitude at most 2M. It is a constant plus the difference of signed prefixes at floor(2n²/d) and floor(3n²/(2d)). Each cut decreases. The total variation along a list is at most 2M, since each cut sweeps each live column at most once.

Each opposite pair contributes at most b times the oscillation of Kg on its span, by comparing the b readings on each side. The pair spans are disjoint within the list. Their total is bounded by 2bM. A tail costs at most another 2bM. Thus three lists cost at most 12Eⱼ per term, and symmetry of K allows the same bound for the second term.

    |Δⱼ| ≤ 24 Eⱼ,      |W₀| ≤ Σ |Δⱼ| ≤ 24 Σ Eⱼ.

The cost on the right is sufficient, not necessary. With P equal pairs, Q opposite pairs and R tails,

    Nⱼ = 2(P+Q)+R,     Nⱼ₊₁ = P,
    Eⱼ₊₁−Eⱼ = 4^j (2(P−Q)−R).
    Σ Eⱼ = Σ (j+1) 4^j (2(Q−P)+R)

where the last line uses Eₘ=0. Geometric decay of E is sufficient. For example P≤Nⱼ/8 at every step gives |W₀|≤48D. Quarter survival is critical. Although three quarters of the blocks disappear, the cost stays constant.

This issue is realizable for abstract signs. Start with a single plus and replace each sign s by (s,s,+,−) repeatedly r times. Each pass recovers the previous list exactly, until the last tail. D=4^r, the initial sum is √D, yet Σ Eⱼ=(r+1)D. This refutes a linear budget from the count rule and square-root total alone. It gives no lower bound for actual Möbius W.

There is a further warning. If b is the largest block size ever present, the absolute initial imbalance of each list is at most 1+2+...+b=2b−1 by the tail decomposition. Thus a linear budget already implies square-root cancellation on each separate list since b²≤Σ Eⱼ. Requiring this as input would conceal a substantial arithmetic obligation.

Even tiny list imbalances cannot force the result for arbitrary signs on this same support. Use one positive contrast u+v from [the preceding construction](SecondSwap.md) on the singles. Its form is 2b² for b proportional to n. Fill all unused sites with alternating signs separately in each remaining ordered list. Each list now has imbalance at most one. The filler paired against any bounded input of magnitude at most one costs O(D) by the two monotone cuts and at most one tail per list. Expanding the form therefore gives 2b²+O(D). Actual Möbius weights have extra structure that this construction ignores.

## Observations and next test

The CSV uses original coordinates and integer cutoffs throughout. It audits disjoint retirements at nine cutoffs for both rules. Direct enumeration through n=2000 checks the partition by first exit. At n=900 the last rule gives changes −45, −46, −9, +354 and W=254. The majority rule lowers the absolute variation from 454 to 254. At n=1000000 it lowers tail sites from 1036 to 658 but raises absolute variation from 122962 to 214966. The original W is −115046 in both runs.

The next test should keep the signed reciprocal crossings of retired blocks. A sufficient intermediate bound is Σ|Δⱼ|=O(n), weaker than bounding Σ Eⱼ. In particular, opposite blocks see only the columns swept between their actual row positions. Counting every live column at every scale discards this information.

Lean checks the scalar parity, tail, drift, product, budget, first-exit, moment and conditional transfer lemmas. The block construction, variation argument, application to V, and examples above are hand arguments or integer computations. No uniform bound on the signed changes is assumed proved.
