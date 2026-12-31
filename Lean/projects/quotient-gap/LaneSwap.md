# What can the nested grids miss?

[Lean](LaneSwap.lean) · [Nucleus replay](LaneSwap.log) · [Exact experiment](swap155.py) · [RealLift](RealLift.md) · [Earlier block geometry](PrimeGram.md)

**Complete lane totals, even with all their signed Fourier phases, do not determine the moving product strip.** This remains true if one also retains the relative error scale of the RealLift table. The obstruction concerns the information retained by these estimates. Only one of the four signings below is the Möbius function.

## Two disjoint exchanges

On squarefree sites coprime to six in (n,√3 n], let f=μ. Use W(f)=Σ f(a)f(b)K(a,b) over ordered pairs, K=1+1{3n² < 2ab ≤ 4n²}. Take two disjoint bundles. Each has k positive sites in H=(1.25n,1.30n] and k negative sites in B=(1.01n,1.05n]. Within each bundle match high and low sites bijectively in the same class modulo Q=3·2^j. Flip both signs of each matched pair. Call the two increments d,e, each −2 on its selected high sites and +2 on its selected low sites.

At every divisor q of Q each increment totals zero in every class. Hence all four functions f, f+d, f+e, f+d+e give identical complete folded polynomials Σ f(a) z^(a mod q), including every Fourier sample at z^q=1. Differences between these readings across levels agree too. Each physical endpoint belongs to at most one matched pair. The four evaluations compare alternative assignments. They provide no extra matching capacity.

On the support of the increments the extra strip is exactly H × H, since 1.25² > 1.5, 1.30² ≤ 2 and 1.05·1.30 < 1.5. By symmetry the mixed difference is

    W(f+d+e) − W(f+d) − W(f+e) + W(f)
      = 2 Σ d(a)e(b)K(a,b)
      = 2 [(Σ d)(Σ e) + (Σ_H d)(Σ_H e)] = 8k².

At least one absolute value is ≥ 2k². In fact at least one changed value differs from W(f) by ≥ 8k²/3 by subtracting W(f) from the other three terms. This conclusion requires no estimate on the common background.

## Growing grids and the actual arithmetic constraint

Here is a hand application of the classical prime progression estimate detailed in [RealLift](RealLift.md). Take Q the largest tower modulus ≤ exp(δ√log n), with δ sufficiently small as there. Choose high sites 5p with p prime and 5p ≡ 1 mod Q, and low primes congruent to 1 mod Q. Each interval supplies order n/(Q log n) choices since 5 is invertible and the progression error is smaller than the main term. Thus k=floor(n^(4/5)) is available twice for all sufficiently large n. These sites lie in R since the small cofactors are 5 and 1, outside PrimePack's list. So L and R lane totals are separately preserved.

At most 4k sites change. A cell of the ordered table changes by O(kn) even by counting every affected pair, since |K|≤2. The smallest leading scale in RealLift is ≫ n²/(Q² log² n). Their ratio is O(n^(−1/5) Q² log² n), smaller than exp(−b√log n) for every fixed b>0 eventually. Hence the same relative asymptotic estimates hold while the mixed difference grows on the scale n^(8/5). Exact strip-weighted cells can distinguish these assignments. The relative estimates alone cannot.

The prime flips break μ(p)=−1, and flipping 5p while keeping its external parent p fixed breaks μ(5p)=−μ(p). There is no counterexample here to the true arithmetic bound. No principal window, RH, GRH or bound on W was used.

## Finite replay

The script uses all eligible squarefree signs in the two intervals, taking equal counts within each class modulo 192 and splitting the matches into disjoint bundles. This version uses no prime progression assumption. It checks all residue totals at 6,12,24,48,96,192 and evaluates all four full ordered forms by clipped prefixes.

    n        sites   k       W(f)      W(f+d)    W(f+e)   W(f+d+e)   mixed
    10000     2222    3       1346       1742      1626       2094       72
    100000   22254  272      15929     446373    442877    1465193   591872
    1000000 222518 2999    −115046   36148354  38654310  146869718 71952008

Lean and leanchecker verified the rectangle kernel, single-class polynomial invariance, mixed identity on CutTwin.W, conditional interaction value and four-corner lower bound. The construction, asymptotic comparison and finite Python replay are separate. A useful next test is to retain the moving truncated lane sums at both product thresholds, where the exchanges cease to be invisible, and seek an arithmetic estimate for their joint signed contribution.
