# Every conductor and the constant on a large-prime range

**Uniform partial bound.** Put L = floor(log₂ n), T = n/L for n ≥ 2. For each prime √(2n) < p ≤ n take the surviving multiples of p in (n,√3 n], squarefree and coprime to six. On the blocks with p ≥ T, the total absolute cost of the constant and all successive conductors is O(n). This holds even for arbitrary surviving signs. The threshold has the correct order for a proof that pays for every ordered entry in absolute value on the full population.

The global signed bound is open. The argument uses no principal window, original cancellation estimate, RH or GRH.

## Keep the quadratic count

Use one [fixed clock](SuccessiveClock.md) of length N = 6q with q dyadic and one root population. Write s_p for each active block size, M_p for its signed sum, and C_d(p) for the signed product contribution on conductor d within that block. A prime label requires p to divide both sites. Their gcd can be a composite multiple of p. The [large labels are disjoint](PrimeDescent.md), but a block of s sites contributes s² ordered entries including its diagonal.

The [fold calculation](OccupancyBand.md) gives, for D = 3·2^j dividing N,

    Σ_{d ≤ D} |C_d(p)| ≤ (D/N) s_p².

Here and below d runs over 3,6,...,N by doubling. In particular the full nonconstant cost is at most s_p². The constant is 4M_p²/3, so the combined cost is at most 7s_p²/3. The estimate Σ s_p ≤ n by itself cannot pay for this.

## Count the large primes, then vary the cutoff

We use π(y) ≪ y/log y. Indeed the central binomial argument in [PrimeDescent](PrimeDescent.md) gives θ(y) ≪ y, and every prime above √y costs at least half a logarithm. The remaining count is at most √y.

For primes in [2^i T,2^(i+1) T), s_p ≤ 2n/(2^i T). Multiplying the square of this bound by the prime count gives

    Σ s_p² ≪ 2^(−i) n²/(T log T).

The implied constant is independent of i and n for sufficiently large n. Sum the geometric series. Since L/log T is bounded, the result is O(n), paying even for the constant and every active period. The finite initial range only affects the constant.

The variable amplitudes in the [candidate crossing argument](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/Bezout.lean#L65-L79) suggest balancing the two size factors before summing. The concrete test here varies the fraction of periods retained, leaving the arithmetic weights intact. For smaller selected primes take all periods through N(p/T)². Their absolute cost per block is at most

    (p/T)² s_p² ≤ 4(n/T)².

There are at most π(T) such blocks, so this also costs O(n). Take the union with the earlier periods through N/s_p for each nonempty block. This adds at most Σ s_p, counting the overlap once. The resulting cutoff is the smaller of N and N max(1/s_p,(p/T)²). Only primes at least T are charged for the constant. This is a single root partition, with no new sweeps or matching claims. No endpoint is allocated to another block.

## A lower bound on the cost of ignoring interference

Take the full arithmetic population. For x=n/p the cofactors in (x,√3 x] coprime to six have count (√3−1)x/3 + O(1). Excluding multiples of j² for j ≥ 5 removes at most (√3−1)x Σ_{j≥5} 1/j² + O(√x), and the series is at most 1/4. All remaining cofactors are squarefree and below p. Thus s_p ≫ n/p when n/p is sufficiently large.

For some fixed K > 1 and every sufficiently large U there are ≫ U/log U primes in (U,KU]. Indeed the elementary A(y) = Σ_{p≤y} log(p)/p = log y + O(1) proved in [PrimeDescent](PrimeDescent.md) gives A(KU)−A(U) ≥ 1 by choosing K large enough. Each summand is at most log(KU)/U.

Hence for √(2n) ≤ U = o(n/log n), just this interval costs

    Σ s_p² ≫ n²/(U log U) = ω(n).

Every real product-mask value on occupied pairs is 0 or 1, so its nonconstant part has absolute value at least 1/3. Even after telescoping periods per pair, paying absolute values before summing the signed entries costs at least a third of that pair count. This applies to actual full Möbius signs. It does not lower-bound the sum after interference inside each block or establish this density for refreshed survivors. For arbitrary signs the all-positive choice also makes the block constants alone superlinear on that range.

## What is left

Let R include every ordered entry outside the selected common-prime blocks. The unpaid expression is exactly R plus the constants for p < T and their nonconstant contributions above the union cutoff. A linear bound on this signed expression would suffice. In particular the prime-tail estimate does not pay the products of masses from different blocks.

At n=900, T=100. The full population has 39 nonempty tail blocks with 53 sites and 81 ordered entries, totalling +118. Restricting the gcd to primes would count only 28 entries and give +48. The refreshed tail has 23 singletons and totals +30. At n=50000, the refreshed tail has 775 blocks, 912 sites and 1210 ordered entries contributing +1623. With the smaller-prime covered periods the paid sum is 52387/32. The remaining inner terms are 73693/32 and the outside contributes 2208, giving W=6148.

[Exact table](tail69.csv) · [Python with NumPy](tail69_check.py) · [Lean](PrimeTail.lean) · [Nucleus replay](PrimeTail.log)

Run python tail69_check.py beside grid_check.py. The absolute columns sum magnitudes after each signed block-period sum. The column new_nonconstant_abs counts only periods beyond the old occupancy cutoff. The Lean file checks the conditional ladder application, cutoff algebra, geometric summation, budget combination, mask floor, finite lower bound and conditional restoration. The arithmetic estimates, Fourier interpretation and sharpness argument are hand proofs.
