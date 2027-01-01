# A power saving for the shared-site correction

[PairCut definitions, replay and tests](PairCut.md) · [Incidence method](PrimeOverlap.md)

**Hand proof.** Keep the definitions and dy/X measure of PairCut. Take 1/3<α<1 fixed, in particular α=3/8. Define g(x) to be the signed sum over other sites sharing a qualifying prime with x. For j=2,3 the following estimate is uniform for H≥2:

    ⟨Σ_x |g(x)|^j⟩ ≪ B^j H^(1+j/2−α j/2) / log(2H).

B is the finite running fourth-root maximum through Y. This dependence matters. No boundedness of B is assumed. At α=1/2 the cubic exponent is 7/4. At 3/8 the quadratic and cubic exponents are 13/8 and 31/16.

## Counting at a marked divisor

Let F=P∪L as in PairCut and m(x) the number of d in F dividing x. If w(x) counts P factors then m(x)≤w(x)+w(x)². For any fixed nonnegative integer k and d in F,

    Σ_{x≤√3 X, d|x} (1+m(x))^k ≪_k X/d.

Indeed expand powers of w, allow the at most two prime factors of d at constant cost and group all other prime indices by equality. For each list of distinct additional primes the count is at most √3 X divided by d times their product (the whole product is in the denominator). The bounded reciprocal sum of P finishes each fixed moment. This counts from 1 and introduces no additive rounding term per list.

Let M_d(y)=Σ_{x in window,d|x} m(x)^(j−1), restricted to supported sites. Set t=4/(4−j), equal to 2 or 4. The inequality for a sum of at most 2H/d terms gives

    ⟨M_d^t⟩ ≤ (2H/d)^(t−1) (H/X) Σ_{x≤√3 X,d|x} (1+m(x))^((j−1)t) ≪ (H/d)^t.

Here each physical x contributes to starts of total length at most H. Since no distinct pair has three qualifying primes, g(x) is the signed inclusion-exclusion over d dividing x of S_d−f(x), with signs plus on P and minus on L. Therefore

    ⟨Σ |g|^j⟩ ≤ Σ_d ⟨M_d (|S_d|+1)^j⟩
                ≪ B^j Σ_d (H/d)^(1+j/2).

The first inequality is the j-th power sum inequality over m(x) terms. The second uses Hölder with t and 4/j and the child bounds in PairCut. The elementary prime counting bound π(u)≪u/log(2u) follows by splitting primes at √u and using the log-prime bound in PrimeDilate. Dyadic summation above H^α gives Σ_P p^(−1−j/2)≪H^(−α j/2)/log(2H). The L contribution costs at most its square. This proves the claim. Constants may depend on α.

## What the saving buys

Write D for the ordered four-site test, G for the admissible pair sum and N for the site count. With α=3/8,

    ⟨ |D − (G² − 4 N S² + 2 N²)| ⟩ ≪ B² H^(29/16) / √log(2H).

Indeed f(x)r(x)=S−f(x)−g(x). In the joint norm the difference from S costs O(√H + B H^(13/16)/√log(2H)), whereas the repeated S costs O(BH). Cauchy–Schwarz bounds the change in the sum of squares by the product of the difference and sum norms. Also the missing ordered pairs in Σ a² versus N² cost at most N+Σ_P (2H/p)² ≪ H+H^(13/8)/log(2H). Apply the exact collision identity in PairCut. Bounded widths are absorbed in the constants.

This saves H^(3/16) and a square root of a logarithm on the error after retaining the two explicit diagonal terms. In units of B² H² this tends to zero even for growing B. The diagonal terms are still present. The argument cannot bound the signed main average by itself. A support-only graph estimate taking absolute values before the prime sums loses the signed child bound, so no such saving is asserted for arbitrary permutations. No extra endpoints, RH, GRH or principal window input are used. This refinement has no separate Lean replay.
