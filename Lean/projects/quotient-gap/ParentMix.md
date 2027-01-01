# Signed interference across parent families

[Lean source](ParentMix.lean) · [Nucleus replay](ParentMix.log) · [exact experiment](parent203.py) · [run table](parent203.csv) · [two actions](PrimePair.md)

**Result.** Cross-parent terms cancel a fraction tending to one of the within-parent energy on the full partition. This follows from the previous short interval estimate. It gives no improved hit exponent. A separate spacing lemma eliminates every repeated composite parent in the short runs that matter.

## A disjoint partition

For n ≥ 9 walk the integers n < x ≤ floor(√3 n) with f(x) = μ(x) on numbers coprime to 6 and zero elsewhere. Reset after reaching ±h, h = ceil(cuberoot n). Keep each hit in the run it closes. Include the tail, possibly empty, for k=p+1 pieces. Assign every occupied site once to m=x/q for q its least prime. Let c(j,m) count these children in piece j. The parent is an address only. Distinct sites never consume a second matching allocation.

    v(j,m) = −μ(m)c(j,m)
    S_j = Σ_m v(j,m)
    D_j = Σ_m c(j,m)²
    X_j = 2 Σ_{m<r} v(j,m)v(j,r)
    D + X = Σ_j S_j² = p h² + tail²

D and X denote totals. A square measures correlations, it does not give a matching or spendable capacity for each product.

## Quantitative relative estimate (hand application)

Let P_j=c(j,1) count prime sites and P=Σ P_j. ParentMix.floorEnergy and interference give

    P² ≤ kD,       P²(D+X) ≤ (kh)² D.

Indeed D_j ≥ P_j² and |S_j|≤h. The same argument works with any single prime owner on each site. By the prime number theorem P ~ (√3−1)n/log n. Use the [previous hand transfer](PrimeWalk.md) from [Ramachandra (11)](https://matwbn.icm.edu.pl/ksiazki/aa/aa31/aa3142.pdf#page=2), giving kh ≪ nρ with ρ=exp(−(log n)^(1/6)/3). Thus

    0 ≤ 1 + X/D ≪ (log n)² ρ² → 0.

This proof needs the tail to count all primes. It uses no assumed linear hit bound, principal window cancellation, RH or GRH. It explains why a large percentage can be misleading. To infer D+X = O(n) we need a relative error O(n/D), possibly much smaller. The previous estimate supplies the gain here, so feeding this conclusion back as independent input would be circular.

There is also a disjoint matching. In each piece take positive sites in order and pair with prime sites in order until one list ends. If a positives and b negative composites occur, P_j+b ≤ a+h. ParentMix.rootMatch leaves at most h primes unpaired per piece, hence at most kh = o(P) in total. The paired positives belong to other parents. No claim about displacement or the remaining composites follows.

## Where the target survives

Completed runs of length ≥ h² contribute at most the band length to p h². For a shorter run, suppose two children qm and rm of a composite parent occur, q<r. Then q²≤m by least-prime assignment and r≥q+2 since both are odd. From n<qm and (h−1)³≤n we obtain m>(h−1)². Therefore (r−q)m≥2m≥h². ParentMix.spacing checks this implication. Such siblings cannot fit in the run.

Consequently all repeated non-root parents there are prime and their children are positive semiprimes. On short completed runs only, write B_j for the number of nonprime occupied sites. Exactly

    D_j = P_j² + B_j + Σ_{m prime} c(j,m)(c(j,m)−1).

Since Σ B_j ≤ n, the remaining one-sided obligation is

    Σ_short [X_j + P_j² + Σ_{m prime} c(j,m)(c(j,m)−1)] ≤ C n.

This is equivalent up to constants to the target. An independent estimate must constrain this signed combination. Neither the spacing nor the relative estimate supplies it. Height h never bounds run length from above.

## Reproduction and verification

Run python parent203.py with NumPy. The cross term is accumulated directly from distinct parents using prefix sums and checked against the squared walk. At n=8,000,000 the 32 completed runs have D=6,278,279,876 and X=−6,276,999,876, leaving 1,280,000. Only two completed runs are shorter than 40,000. All 357,735 prime sites in the completed runs admit distinct positive partners. The tail adds D=14,970,181 and X=−14,964,556. These are finite observations.

Independent Sage 10.9 calculation on Nucleus reproduced completed (D,X) for n=125,216,1000,8000,64000. FVLT SignedCofactorReadout gave −69 on (32000,64000], used solely as a sieve checksum on that different band.

Lean and leanchecker cover the two inequalities, matching count and spacing implication. Partition interpretation, prime counting, analytic asymptotics and short-run reduction are hand arguments. No uniform linear bound is claimed.
