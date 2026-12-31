# What the successive conductor differences measure

[Lean](CrossFold.lean) · [Replay](CrossFold.log) · [Integer experiment](fold122.py) · [Folded](Folded.lean) · [Six slots](FockResidual.lean)

## Transport

For a reduced positive step h/m, two odd product representatives differ by 2k. The turn equation is mk=n²h, soluble on the odd grid precisely when m divides n². A whole-turn wrap preserves the reduced denominator. This does not ensure actual factorizations. At m=3·2^j the admissible j are 0 through 4 at 900 and 0 through 6 at 1800. At 899 and 901 there are none. A sum of steps with a unique deepest positive dyadic depth has odd numerator at that depth. The factor three may reduce, but the dyadic part survives (deepest).

## Signed transfer from the six-slot identity

Use the original ordered strip weight μ(a)μ(b)(1+indicator(3n²<2ab≤4n²)), p=ab. Sites are squarefree and coprime to six in (n,√3 n]. Aggregate identical products once with their multiplicities. Write X,Y for the signed sums on p congruent to 1,2 modulo three. Thus W=X+Y.

At depth j, m=2^j. In each residue r modulo m, slot k is the signed sum at p=r+mk modulo 6m. One opposite pair of slots is empty because products avoid multiples of three. In the notation of FockResidual the alternating energy is Q₂. Q₆ is the sum of squared differences between the three even-minus-odd slot contrasts grouped by residue modulo three. The order of these contrasts is immaterial. They are 0, ΔX and ΔY, with Δ denoting the difference of the two children. Thus

    Q₆ − 2Q₂ = −6 ΔX ΔY.

This is the real signed specialization of the slot algebra. It is a different application from the twisted lane estimate in Folded. No analytic grid bound is transferred. For child totals (a,c) and (b,d) the contrast plus 12(ac+bd) equals 6(a+b)(c+d). Therefore at any stopping depth J,

    6XY = Σ_{j<J} 2^j Σ_r (Q₆ − 2Q₂) + 2^J Σ_r 6 X_{J,r} Y_{J,r}.

The last term vanishes once the modulus separates distinct products. The six-slot modulus at split j is 3·2^(j+1). Probes are available even when a phase step cannot transport odd products. The recursion partitions each level, and the weighted remainder pays for the next split exactly. Levels share observations. No endpoint is assigned fresh matching credit. This is not an endpoint-disjoint matching theorem.

## Worked examples

|n|X|Y|W|6XY|
|---:|---:|---:|---:|---:|
|899|136|104|240|84864|
|900|154|100|254|92400|
|901|194|158|352|183912|
|1800|342|−238|104|−488376|

At 900 the first contribution is −92400. Through j=2 the prefix is 4102512 and the weighted remainder is −4010112. The final answer is positive. Early signs alone do not predict compensation. These are integer Python checks of every split. Lean proves the general finite recursion, its algebra, the odd-grid test and the dyadic divisibility implication.

## Open estimate

Three times W² equals 3(X²+Y²) plus the complete scan. A bound on the scan alone cannot control a single occupied lane. The exact target inequality in necessity is equivalent to a square bound and cannot serve as independent input. A separate estimate of the two lane squares or their joint compensation is still required. No original bound, principal window, RH or GRH was assumed.
