# Vernier interference between retirement depths

[Lean](DepthVernier.lean) · [Integer audit](depth_check.py) · [Cases](depth.csv) · [Prior averaging](PairCascade.md)

**Result.** The contribution from sufficiently separated depths is uniformly O(n), with an explicit, population-dependent cutoff. The signed form on the remaining band is open. No principal-window bound, RH or GRH enters.

## A signed depth measurement

Take the D squarefree sites coprime to six in (n, floor(√3 n)]. Set K(d,e)=1+[3n²<2de≤4n²]. On the three increasing lists of lower and upper |4a−3b|=1 partners and singles, follow the prior averaging algorithm. At depth j a live block has 2^j sites of one sign. Retire an odd tail, retire opposite consecutive blocks and carry equal blocks together. Use either the last or majority tail rule from the prior note.

Write Uⱼ for the sites retiring at depth j, Rⱼ for their count and rⱼ for μ restricted to them. Each site belongs to one Uⱼ. Put Bⱼₖ=⟨rⱼ,Krₖ⟩. Every ordered product belongs to one cell, with a factor of two only when combining distinct transposed cells. This spends no endpoint twice as a retired site. It does not provide a matching of individual products on disjoint vertices.

    C₀ = Σ Bⱼⱼ,    Cₕ = 2 Σ Bⱼ,ⱼ₊ₕ  for h>0
    F(t) = Σ Cₕ cos(ht),    W = F(0).

This is the real quadratic response to phase exp(ijt) at depth j. F(0)−F(π) isolates twice the odd-lag sum. An adjacent-depth term is a genuine mixed product. In contrast, the change in the live form at step j already contains Bⱼⱼ and all later cross terms in row j.

## Hand proof of the remote bound

Remove the possible tail from each retired list at depth j. In any prefix, complete opposite pairs sum to zero. At most one incomplete pair contributes, with absolute value at most b=2^j, even when retired holes separate its sites. The constant part of K vanishes on the complete pairs. The strip part is a difference of two prefixes at floor(2n²/e) and floor(3n²/(2e)). A tail contributes at most 2b to the full reading. Hence all three lists together give

    |(Krⱼ)(e)| ≤ 12·2^j,       |Bⱼₖ| ≤ 12·2^j Rₖ.

For integer L≥0 let G=Σ 2^k Rₖ. Summing earlier depths j<k−L as a geometric progression gives

    2 Σ_{k−j>L} |Bⱼₖ| ≤ 24 Σₖ (2^max(k−L,0)−1) Rₖ ≤ 24 G / 2^L.

This estimate is uniform in phase as well. Choose the least L≥0 with 2^L D≥G, using L=0 for an empty population. Then

    |W − Σ_{0≤h≤L} Cₕ| ≤ 24D.

The estimate is unconditional, but L may grow. If Nⱼ counts live blocks, Rⱼ=2^j(Nⱼ−2Nⱼ₊₁). Thus 2G=D+Σ 4^j Nⱼ by telescoping. Even a hypothetical O(D log D) live budget would only require O(log log D) neighboring lags. No such hypothesis is used. Bounding G by O(D) would already impose the strong budget discussed in the prior note.

## Test of sign sensitivity

The script checks nine cutoffs under both tail choices. It compares all cells with direct enumeration through n=2000 and the alternating response with an independent signed prefix calculation throughout. For each frozen partition it enumerates every whole-depth sign flip modulo a global flip. The mean equals C₀ and the variance equals Σ_{j<k} (2Bⱼₖ)² by independent sign orthogonality. Both identities are checked exactly. Flips preserve the last-tail algorithm because every merged or opposite pair shares its eventual retirement depth. With majority selection the partition is held fixed during the diagnostic. Modified signs are controls only.

At n=900, W=254. Last-tail coefficients are (398,−56,−40,−48), majority-tail coefficients (116,90,40,8). The same W is respectively the minimum and maximum over the two separate flip ensembles. Negative adjacent interference is not invariant even for the actual weights. At n=1000000 the last-tail partition has D=222518, G=1217068 and L=3. The retained sum is −106090 and the remote remainder −8956. Both partitions at every tested cutoff needed L≤3. No fixed-width assertion follows.

## Why geometry cannot force a small near band

Here is a hand example with alternate signs on the same sites. Use two intervals (1.31n,1.32n) and (1.535n,1.54n). The first consists of singles on the active support. The second contains linearly many singles in residue 5 modulo 24, by [the earlier counting argument](SecondSwap.md). Each interval therefore contains a consecutive run of linearly many singles. Pick an equal power-of-two size b proportional to n in each run, starting at an odd one-based list position and leaving at least one unused site after the second run. Assign + to the low run and − to the high run. On each list fill all remaining sites in alternating order starting with +.

Under last-tail pairing, the gaps before and between runs are even. All fillers retire at depth zero. The two runs merge internally until each is one block, then retire together at depth log₂ b. The low-low, high-high and low-high kernel values are 2, 1 and 1 respectively. The last same-depth cell is b². By the depth-zero bound, the filler self term and both mixed orientations cost at most 36D together. For b≥4 there are no adjacent interactions at all. Thus pairing geometry alone allows quadratic mass even with bounded initial imbalance on each list. This construction does not assign the actual Möbius signs.

The remaining task is to control the same-depth form and the signed nearby lags jointly for the true population. A next diagnostic is to split C₀ into its diagonal and distinct-site parts and retain the exact reciprocal crossings with the neighboring lists.

Lean checks the scalar identities, prefix and finite sum implications, geometric lag bound, cutoff transfer, budget identity and contrast arithmetic. The identification with the ordered blocks, asymptotic construction and Fourier interpretation are hand arguments. The numerical tests are separate.
