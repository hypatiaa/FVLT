# Prime labels above a growing threshold

[PairSix](PairSix.md) · [PrimeDilate](PrimeDilate.md) · [Lean](LabelTail.lean) · [Nucleus replay](LabelTail.log) · [Script](tail217.py) · [Table](tail217.csv)

**Hand theorem.** The six-edge test can use just the logarithmic contribution of prime labels above z=max(13,(log X/100)²). A site with no surviving label contributes zero. A site carrying both kinds retains its original Möbius orientation, including the sign of its small factors. No uniform bound for the surviving test has been proved.

## Definition and Fourier construction

Use real 2≤X≤Y, 1≤H≤X^(2/3), windows (y,y+H] inside (X,√3 X], measure dy/X on the start interval, and empty integrals for empty domains. Put f(x)=μ(x) on integers coprime to six and zero elsewhere. Take

    w(x)=f(x) Σ_{q|x prime, q>z} log q / log X,     T=Σ w(x),   S=Σ f(x).

The corresponding Fourier pen is exactly

    Σ_x w(x) exp(π i s x)
    = −Σ_{q>z prime} (log q/log X) Σ_{y/q<a≤(y+H)/q, q∤a} f(a) exp(π i s q a).

The inner address is the actual child at qa. Its sign changes by fresh multiplication. Each prime receives only its log share. For the fourth-order test take s=0 and keep the original four distinct physical sites. Require that every pairwise gcd have no prime above H^β with β=7/8 if H≤√X, β=1/2 otherwise. This uses a slightly higher cutoff than PairSix on short widths. Write F for the ordered sum of products of four weights passing all six tests. If expanded into parent labels, every comparison is made on the reconstructed sites, never just their parents. A prime label may recur when the gcd cutoff allows it.

Define B=max(1,sup ||S||₄/√H) and E=max(1,sup ⟨F⟩/H²) through Y with the indicated start measure. Then B⁴ ≍ E with absolute constants. This is an equivalence of running maxima. It neither compares single windows nor establishes a new growth bound on B. No principal window, RH, GRH or statistical assumptions enter.

## The missing endpoints

Use U=X,M=H or U=X/p,M=H/p for a qualifying shared prime p≤H. The scaled starts t have measure dt/U, U≥X^(1/3), 1≤M≤U^(2/3). For M<q≤z a prime contributes at most one multiple. Paying for every such endpoint separately can be too expensive. Let V(t) be the sum of log q over these primes with a multiple in (t,t+M], ignoring support and sign. Then

    ||V||₄ ≪ √(Mz).

Here is a direct proof. Suppose z>M. In the fourth power group terms by r distinct primes with multiplicities k_i summing to four. For each prime choose an offset in 1,...,ceil M from floor t. The simultaneous divisibilities select one residue class of floor t modulo the product by the Chinese remainder theorem. This product is at most z⁴≤U for large X, so the measured intersection is at most a constant times M^r divided by that product. Small X can be absorbed by a constant. The elementary prime count in PrimeDilate and partial summation give

    Σ_{M<q≤z} (log q)^k/q ≪ (log z)^(k−1) (1+log(z/M)).

Thus each pattern costs at most a constant times A^r (log z)^(4−r) where A=M(1+log(z/M)). Both A and log z are O(√(Mz)). This counts simultaneous endpoints, with no claims of independence. The argument uses an average over starts.

## Scale and row control

Write B_* for any running bound covering the unweighted child windows used below. Use B throughout for the forward norm estimates, or the short-width B_s when all those windows have width ≤√U. With λ=log X, at either of the scales above the small-label sum on the unweighted sequence satisfies

    ||Σ_{t<a≤t+M} f(a) Σ_{q≤z prime,q|a} log q ||₄
      ≤ (4+o(1)) B_* √(Mz) + O(√(Mz)).

For q≤min(z,M), q≥5, the prime-free telescoping in PrimeDilate bounds the unweighted q-row by B_*√M/(√q−1)+1 in fourth norm. The terms +1 cost O(min(z,M)). For clarity, the central binomial bound on (m,2m] and successive halving with integer rounding give θ(u)=Σ_{q≤u} log q ≤ (2 log 2+o(1))u ≤ 2u for large u. Partial summation gives Σ_{q≤z} log q/(√q−1) ≤ (4+o(1))√z. The other primes use V above. Every scaled window in the telescope keeps the same width exponent and start measure. Bounded scales are harmless.

Replacing log x by log y in the full log sum has error O(MH/X) = O(√M), since M≤H≤X^(2/3). The log y/log X factor is 1+O(1/λ). For the row on multiples of p first write x=pa with p∤a. Extend to all cofactors with the formal additive log weights of p and a. At most one excluded multiple of p in the cofactor window needs correction since p²>H, of total normalized cost O(1). If p≤z its own small weight (log p)/λ times the cofactor sum costs at most o(1) B_*√M. In particular, for t_p=Σ_{p|x} w(x),

    ||T−S||₄ ≤ (0.04+o(1)) B_*√H + O(√H),
    ||t_p||₄ ≤ (1.04+o(1)) B_*√(H/p) + O(√(H/p)).

The estimates are uniform as X grows. The O terms become negligible relative to a divergent record, not necessarily in absolute units.

## Transfer with all six masks

The bounds above give ||T||₄≪B√H and ||t_p||₄≪B√(H/p). Also |w|≤2. Here are details of applying PairCover, PairRows and PairSix to these weights. Incidence bounds are on the original support. In neighbor sums replace each clique contribution by t_p−w(x). The same Hölder estimates apply with |t_p|+2. In an ordered distinct triple or fourth sum write b,c,d for the sums of powers 2,3,4 of its weights and s for their sum. The polynomials become

    s³−3sb+2c,      s⁴−6bs²+3b²+8cs−6d.

This follows by subtracting coincident indices from the product with s. Each of b,c,d costs O(site count) on any clique or neighborhood. The other coincidence corrections in the wedge, path and triangle estimates involve bounded factors only. A free vertex uses T; on a one-prime triangle the two remaining sites give (t_p−w(x))²−(b−w(x)²). Mixed triangles and cycles use the same absolute incidence bounds. Thus the zero- and one-legal-pairing classes have integrated absolute signed sums O(B⁴ H²/log(2H)) by those proofs.

Write G for the ordered admissible pair sum using w, and P for the ordered distinct four-site sum testing one prescribed matching. The row subtraction in PairCut is valid for arbitrary symmetric zero-diagonal pair weights. In its joint norm proof use row w(x)(T−w(x)−g(x)) with weighted neighbor sum g. The same O(BH) joint norm holds by summing O(BH/p) for each qualifying prime. Thus

    T² = G + Σ t_p² + O(H),
    ⟨P⟩ = ||G||₂² + O(B² H²),
    ⟨F⟩ = 3||G||₂² − 2||T||₄⁴ + O(B² H² + B⁴ H²/log(2H)).

The first error counts the diagonal using Σ H/p ≪ H. The last identity uses PairSix inversion and the weighted distinct fourth polynomial. No new endpoint credits enter. These give E≪B⁴.

First restrict both maxima to H≤√X, calling them B_s,E_s. If B_s⁴/E_s diverges along cutoffs, take near maximizers of B_s. Then X,H,B_s tend to infinity. Along a subsequence write s=lim ||T||₄/(B_s√H), g=lim ||G||₂/(B_s² H). We have

    s≥0.96,     s²≤g+1.04² log(8/7),     3g²−2s⁴≤0.

The middle bound uses Σ_{H^(7/8)<p≤H} 1/p→log(8/7) by PrimeDilate. Lean checks g≥0.84s², so 3g²−2s⁴≥(73/625)s⁴>0, a contradiction. Therefore B_s⁴≪E_s.

If B⁴/E diverges, B_s/B→0 and near maximizers must have H>√X. For p>√H, H²≤Xp by H³≤X². The row estimates now use B_s, while the whole-window bound uses B. Consequently Σ t_p² is negligible in L² after division by B²H. The same limiting variables using B satisfy s≥0.96 and g≥s², again impossible. This proves the comparison.

A uniform E would give HitGrid via the previous real-window conversion. The remaining target is a signed test over large selected prime labels with small cofactor signs retained. The cutoff is logarithmic in X. It gives no power saving for the fourth moment, p(h), W₀ or W(g). The next test is whether two prime choices leading to one site can be combined before summing over disjoint sites. Replacing the surviving shares by independent signs is inadmissible.

## Verification

Nucleus Lean and leanchecker check endpoint and scalar inequalities, Newton polynomial steps, sign algebra and the numerical margin. Divisor estimates, congruence counting, graph transfer and limiting argument are hand proofs.

Run python tail217.py > tail217.csv. Integer masks and prime-parent signs are checked exactly. The weighted sums use floating logs. The residual compares distinct-polynomial and matching identities. The cutoff is 13 throughout these finite examples, so they do not test asymptotic growth of z. The width-45 example drops 385=5·7·11. The width-280 case was selected for an active 7/8 edge. The two controls permute signs on the same sites. The mismatch column counts failures of the actual fresh-prime parent sign, endpointQ counts small cofactor labels beyond child width in qualifying rows. No uniform estimate is inferred.
