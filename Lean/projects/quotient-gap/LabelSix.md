# Six turns and four distinct prime parents

[LabelTail](LabelTail.md) · [PairSix](PairSix.md) · [PrimeDilate](PrimeDilate.md) · [Lean](LabelSix.lean) · [Nucleus replay](LabelSix.log) · [Experiment](sixphase218.py) · [Table](sixphase218.csv)

**Hand theorem.** The LabelTail test remains equivalent up to constants in running maxima if the four selected prime labels must also be distinct. The four physical sites are still distinct and all six gcd restrictions stay in place. This is a reduction. The uniform signed upper estimate on what survives remains open.

## What interferes

Use the exact domain of LabelTail. For 2≤X≤Y, 1≤H≤X^(2/3), integrate windows (y,y+H] contained in (X,√3 X] with dy/X. Let f be Möbius restricted to integers coprime to six, S its window sum, B=max(1,sup ||S||₄/√H) over these scales. Write λ=log X and z=max(13,(λ/100)²). Set

    v_q(x) = f(x) 1_{q|x} log q/λ      (q prime, q>z),
    w(x) = Σ_q v_q(x),   T = Σ_x w(x).

For x=qa supported, the incoming pen is −f(a) exp(π i s qa) log q/λ. At the same x all such incoming contributions have the same sign and phase. Their pairwise real cross terms are nonnegative at every s. There is no destructive interference among the actual arrivals at one site. This does not preclude interference between different sites.

Keep the ordered four distinct sites with no common prime above H^β in any pair, β=7/8 for H≤√X, β=1/2 otherwise. Form the sum F* of products of four v over those tuples, choosing a distinct q for each slot. Other factors of the four integers may coincide as allowed by the masks. Different labels of one site use its log shares only. There is no new endpoint capacity. The theorem is

    E = max(1, sup ⟨F*⟩/H²) ≍ B⁴.

## Exact projection

For each prime independently in a finite product quadrature use Z=2 exp(π i k/3), k=0,...,5 with respective weights (4,3,1,0,1,3)/12. This is a deterministic algebraic average over auxiliary turns. There is no averaging hypothesis on f. The moments of orders 0 through 4 are 1,1,0,0,0. One can use integer arithmetic in the basis 1,√(−3). With five equally spaced turns and weights (1+cos(2πk/5))/5 the fourth moment would instead be 8 because 4+1 wraps to zero modulo 5.

Put W(x)=Σ Z_q v_q(x). The quadrature of the ordinary product of four W's equals the distinct-label expansion term by term. The same Z_q is used at every site carrying q. Conjugating alternate factors would change the filter. Evaluate all six physical gcd masks before the quadrature. From here on use the zero-frequency physical reading. The auxiliary phase is an extra prime coordinate, not a change of the physical frequency.

For comparison, a real auxiliary sign R=Σ ε_q v_q gives a longer identity. With F the symmetric four-linear masked sum, the result equals

    F(w,w,w,w) − 6 Eε F(w,w,R,R) + Eε F(R,R,R,R)
    + 8 Σ_q F(v_q,v_q,v_q,w) − 4 Σ_q F(v_q,v_q,v_q,v_q).

This follows by sorting label multiplicities as 1111,211,22,31,4. A second finite construction takes the product of 1+ξ_j for j=2,3,4 with each ξ_j uniform over the j roots of −1. Each factor has moment 1 below j and zero at j by the binomial theorem, giving the same projector on a 24-choice grid. The six-turn version keeps modulus two.

## Norms of the extra coordinate

Write A for quadrature and use joint norms in y and the turns. For fixed real coefficients c_q,

    (A |Σ (Z_q−1)c_q|⁴)^(1/4) ≤ 4 (Σ c_q²)^(1/2).

In the absolute fourth power all singleton labels vanish. Bound each remaining product of four centered factors by 81 and the index sum by three pairings, with 243<256. By Minkowski the same bound holds with the right side using the individual L⁴ norms in y.

Write T' for the sum of W and t'_p for its sum on multiples of a conflict prime H^β<p≤H. Write t_p for the original w row. In applying running bounds below, restrict B to the width exponent being considered. For a whole window use M=H. For a p row use M=H/p, start y/p and measure unchanged. If M≥1 then the centered field has these contributions.

* Labels q>M other than the named p occur at most once among the cofactors. Sum their squared coefficients at each site using Σ log q≤log x. The quadratic sum is O(M), hence their joint norm is O(√M).
* In a p row the label p itself, when retained, costs at most (log p/λ)(B√M+1) before the factor four, since p²>H. Remove at most one cofactor divisible by p from the other labels at bounded total cost.
* For q≤M use the child recurrence of PrimeDilate. The sequence ℓ² norm of the individual L⁴ bounds is at most

      B √M [Σ_{5≤q≤M prime} (log q)² / ((√q−1)² λ²)]^(1/2) + O(√M).

  The bracket before the square root is ≤(log M)²/(2λ²)+O(1/λ), by the elementary prime sum of PrimeDilate. The previous bullet's p cannot occur among these q.

Consequently the joint norms are O(B√M) including the original LabelTail means. On divergent records where H≤X^(1/10000), the limsup of each centered norm divided by B√M is ≤0.002, uniformly in the named p. Indeed 4(1+1/√2)/10000<0.002. The only O(√M) terms here vanish after division by B√M.

## Keeping the graph masks

Let G' be the signed ordered admissible pair sum with W, and G its version with w. Write F(W) for the masked fourth sum before quadrature. The polynomial estimates of LabelTail give

    G' = (T')² − Σ_p (t'_p)² + O(H),
    ⟨F*⟩ = ⟨A [3(G')²−2(T')⁴]⟩ + O(B²H²+B⁴H²/log(2H)).

Here p runs over conflict primes. For clarity the graph identities are polynomial over the complex numbers. The collision formula subtracts row squares and adds twice the sum of entry squares. Taking absolute values of the errors uses the same joint norm bounds with |W|≤4. The marked clique counts depend only on y, so their Lᵗ bounds in PairCover are unchanged on the product space. In the wedge and path estimates use |t'_p|+4 and Hölder in that space. The mixed cycles are counted absolutely, and the single-clique polynomials use bounded power sums as in LabelTail. Thus no estimates for individual choices of the turns are required. These bounds imply E≪B⁴ including bounded widths.

## First width range

Restrict both maxima to H≤X^(1/10000). Suppose B⁴/E diverges along cutoffs and take near maximizers of B. Both X and H diverge. Divide first-degree quantities by B√H, second-degree quantities by B²H and fourth-degree quantities by B⁴H². All following bounds in this paragraph are limits along a subsequence or upper limits.

The original real T has L⁴ norm s in [0.96,1.04] by LabelTail. The real G has L² norm g satisfying s²≤g+1.04²·0.134 since Σ 1/p tends to log(8/7)<0.134. Thus 3g²−2s⁴>0.09. The joint norms of T',T are ≤1.05 and their difference has norm ≤0.002. The same bounds hold for each p row in its own normalization B√(H/p), using LabelTail for its mean upper bound. Hence the L² norm of G'−G is at most 0.002·2.1·(1+0.134), and the two L² norms of G',G sum to at most 2.5. Indeed each first-degree norm is at most 1.04+0.002=1.042 and 2·1.042²·1.134<2.5. Factoring the powers and using Hölder, the normalized change in the leading expression costs at most

    3·0.002·2.1·1.134·2.5 + 2·4·0.002·1.05³ < 0.06.

The normalized masked average therefore stays positive, contradicting its upper bound tending to zero. This proves the comparison in the first range.

## Fifteen extensions

Use t₀=1/10000 and t_{j+1}=min(2/3,2t_j/(1+t_j)). Before capping, t_j=2^j/(9999+2^j). At step 15 the cap has been reached. Always keep the original piecewise β. Suppose the comparison holds through t and fails at the next exponent. Along divergent records the earlier running bound divided by the new B tends to zero, since the earlier E is at most the new E. For every d>√H with d≤H,

    H/d ≤ (X/d)^t

by taking logs. Thus the conflict row bounds with M=H/p now use the earlier bound, including all further children. The sum of their squares is negligible in normalized L² because the reciprocal prime sum is bounded. The leading expression reduces to ⟨A (T')⁴⟩ in normalized units.

Write a_q=Σ_x v_q(x), and P,U,D for the sums of powers 2,3,4 of a_q. The exact ordinary fourth moment in the turns is

    A (T')⁴ = T⁴−6PT²+3P²+8UT−6D.

For q>H the sitewise bound gives sums of absolute j-th powers O(H) for j≥2. For q≤H use the child recurrence as above. The ℓʲ bound for j=3,4 has leading factor O(B√H/λ) by convergence of Σ (log q/(√q−1))^j, with additive O(H^(1/j)). Thus U and D vanish in normalized L^(4/3) and L¹ respectively. For √H<q≤H the square sum uses the earlier running bound and vanishes as well. The rest gives limsup ||P||₂/(B²H) ≤ (log H/log X)²/8 in the limsup sense, hence at most 1/18. With s≥0.96 and r the limiting normalized norm of P, Cauchy gives a lower limit at least s⁴−6rs²+3r²>1/2. This again contradicts divergence, completing the induction.

No endpoint has been duplicated as matching capacity. The argument imports no principal window, RH, GRH or probabilistic cancellation. It proves no new unconditional order for the hits or W(g). The next arithmetic question is whether the distinct parent labels allow a signed estimate by coupling the four cofactor windows at their shared start y.

## Verification

Lean on Nucleus checks the projector moments given u²=−3, the wrap term, scalar identities, margins and log-scale induction algebra. The analytic estimates, graph transfer, representation and supremum argument are hand proofs. Run python sixphase218.py > sixphase218.csv. Exact integer arithmetic checks the prime multiplicity projection against direct distinctness. Log weights are floating diagnostics. The cutoff is 13 in these examples. At X=14720,H=120 the projection drops 61344 ordered label assignments and keeps 3629136. The dropped signed contribution is approximately 117.83 with actual signs and −173.56 with shuffled signs. No uniform estimate is inferred.
