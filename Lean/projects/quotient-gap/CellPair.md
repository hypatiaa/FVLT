# One local pair coefficient

[BlockPen](BlockPen.md) · [PairCut](PairCut.md) · [PairRows](PairRows.md) · [PrimeDilate](PrimeDilate.md) · [Lean](CellPair.lean) · [Nucleus replay](CellPair.log) · [Script](cells221.py) · [Data](cells221.csv)

**Hand theorem.** One complex pair coefficient per start cell of width H/128 suffices for a running fourth moment test. It uses sharp windows, a growing prime label threshold, distinct labels within each pair, and four distinct physical sites in the final test. No Fourier truncation is needed. This is a new equivalent test, with no new growth bound for the Möbius walk. It changes the masks and localizes the start variable. It does not discard all but one global Fourier coefficient of BlockPen.

## Definition

Use 2≤X≤Y, 1≤H≤X^(2/3), λ=log X. Put f(x)=μ(x) at integers coprime to six in (X,√3 X] and zero elsewhere. Use all real starts with dy/X as in BlockPen. Let S(y) be the sum in (y,y+H], B=max(1,sup ||S||₄/√H) over these scales. BlockPen compares this padded B with the contained-window maximum. PrimeDilate gives the continuous to discrete connection to HitGrid. B is finite at each cutoff. Its uniform boundedness is open.

Set R=H^(2/5), z=√λ. At x select a prime q|x above z, with share a_q=log q/λ. Write w(x)=f(x) Σ a_q over those choices and T=Σ w in the window. A supported child x=qb carries −f(b) a_q, where f on the child scale uses the divided band (X/q,√3 X/q]. For x≠u put

    A(x,u) = f(x)f(u) Σ_{q|x,r|u, q,r>z distinct primes} a_q a_r

if gcd(x,u) has no prime above R, and zero otherwise. Set A(x,x)=0. Let G(y) sum A on ordered pairs in the window.

Partition the start line into cells I of width l=H/128 with centers c. The origin can be chosen separately at each scale. Use the original pen at s=1/(3H) and its opposite. Put

    M_I F = (1/l) ∫_I F(y) exp(π i (y−c)/(3H)) dy,
    b_I(x,u) = A(x,u) M_I 1_{both sites in window}.

For I=[a,b) the start interval is [max(a,max(x,u)−H), min(b,min(x,u))). If its length t is positive and midpoint v, the multiplier is exactly

    (t/l) sinc(πt/(6H)) exp(π i (v−c)/(3H)),

where sinc(t)=sin(t)/t. Otherwise it is zero. The positive and negative pair frequencies correspond to the first half-integer pair modes of BlockPen on length 3H. The new analysis uses 384 cells per such length. Multiplication by a cell indicator mixes global modes. In particular the real part on a cell is nearly the ordinary mean. No frequency gain is attributed to the turn itself.

Define

    D = (l/X) Σ_I Σ_{x,u,v,w all distinct} b_I(x,u) conjugate(b_I(v,w)),
    E = max(1, sup D/H²).

The sum is real by pair exchange. Then E ≍ B⁴. The distinctness and gcd restrictions on labels and sites inside a pair do not constrain labels or gcd across pairs. The starts of the two pairs can differ inside the same cell. Ordered correlations supply no matching capacity. Physical sites are distinct in every retained term.

## The local projection

Use the norm with measure l/X on cells for M and let P denote ordinary cell averaging. Both maps contract L². Suppose B diverges and take near maximizers through Y. Then X,H diverge. For 0≤t≤l,

    ||S(·+t)−S||₄ ≤ 2 B √t + O(1),
    ||S²(·+t)−S²||₂ ≤ (2 B √t + O(1)) 2 B √H.

The first bound uses the two strips of length t with padded starts, charging at most one site per strip below unit length. For F=S², the variance identity on each cell integrates |F(y)−F(v)|² over its square with factor 1/(2lX). Group the two orders by t=|y−v| and enlarge the start domain to the full line. Thus

    ||F−PF||₂² ≤ (1/l) ∫₀ˡ ||F(·+t)−F||₂² dt
                  ≤ (8l/H+o(1)) B⁴H².

Here the squared leading difference is 16 B⁴Ht. The calculation is for a fixed grid. A preliminary factor 4 in the variance budget was too small because both orders occur in the cell square. Since F≥0 and cos(π/768)>0.999, Re M F ≥ 0.999 P F. Orthogonal projection now gives

    liminf ||Re M S²||₂/(B²H) ≥ 0.999 √(1−8/128) > 0.965.

## Prime inclusion and the adverse terms

Let P consist of primes ≥5 in (R,H], L of products of two different such primes ≤H, and J={1}∪P∪L. Write S_d,T_d for the sums of f,w on multiples of d. Define

    C_d = Σ_{z<q≤R, q prime ≥5, dq≤H} a_q² S_{dq}².

The same q never divides d. For distinct sites every common divisor divides the difference, so no three P primes can be common and a shared label above R already conflicts. Inclusion and exclusion gives

    G = T² − Σ_P T_p² + Σ_L T_d² − C₁ + Σ_P C_p − Σ_L C_d + O(H).

Only diagonal removals are inside O(H). The absolute total of these is bounded by a constant times Σ_{d∈J} H/d since Σ_{q|x} a_q≤2 and d≤H. By PrimeDilate partial summation, Σ_P 1/p tends to log(5/2)<0.917 and Σ_L 1/d is at most half its square. For bounded H use larger constants.

Here are the uniform child bounds needed for this expansion. For squarefree m≤H coprime to six of the form d or dq with d∈J and q an additional prime,

    ||S_m||₄ ≤ B √(H/m) ∏_{p|m}(1−1/√p)⁻¹ + O(1).

Indeed, divide by m and remove the primes of m from the child. For a subset A of forbidden primes and p∈A the A-free sum equals the (A minus p)-free sum plus the A-free sum at scale divided by p, by fresh multiplication. Iterate through all full widths then charge O(1) per terminal branch. In the applications m=d or dq with d∈J and q an additional prime. Process the large primes of d first. Their powers allow at most two positive full divisions per such prime, and the last prime has one terminal tail. All full divisions give admissible padded scales, since H/e≤(X/e)^(2/3) and X/e≥X^(1/3) for e≤H. Small X is harmless.

Uniformly for d∈J, ||T_d−S_d||₄=o(B√(H/d)) along divergent records. Replacing log x by log y in the full squarefree log sum costs O((H/d)H/X)=O(√(H/d)) for large X, and log y/λ differs from one by O(1/λ) on active starts. The omitted primes through √λ have total weight O(log(2λ)/√λ). Their rows either use S_d, the bound for S_{dq}, or at most one site when dq>H. Hence the asserted error, and ||T_d||₄≤(1+o(1))B√(H/d) since all factors of d exceed R.

For M=H/d let V=min(R,M). Triangle inequality on C_d and the child bound imply

    ||C_d||₂/(B²H/d) ≤ (log V)²/(2λ²)+o(1).

Indeed Σ_{q≤V} (log q)²/q = (log V)²/2+O(log(2V)) by PrimeDilate. The correction from (1−1/√q)⁻² contributes O(1) before dividing by λ² by summability. The additive constant in each child bound is absorbed relative to B√(M/q) as B diverges. All errors are uniform. Without divergence the same arguments give absolute O(1) bounds in these units.

The favorable terms Σ_L T_d² and Σ_P C_p are pointwise nonnegative even after taking Re M. The three adverse costs in units B²H have combined upper limit bounded by

    0.917 + (2/5 · 2/3)²/2 + (0.917²/2) (1/5 · 2/3)²/2 < 0.96.

Here H/d≤H^(1/5) for d in L. Take the scalar product of Re M G with the nonnegative unit vector in the direction of Re M S² and apply Cauchy to the adverse terms. The diagonal cost vanishes in these units. Consequently liminf ||M G||₂/(B²H) ≥ 0.005 on divergent near records. The upper estimate ||M G||₂ ≪ B²H holds throughout.

## Four different sites

For each I set r_I(x)=Σ_u b_I(x,u). Subtract all common endpoints by the exact identity

    D = ||M G||₂² − (l/X) Σ_I [4 Σ_x |r_I(x)|² − 2 Σ_{x,u} |b_I(x,u)|²].

For a fixed first pair the excluded second pairs touch one endpoint or the other. Both orders of the first pair need adding back once. The bracket may have either sign. The second sum costs O(H²) after integration by contraction and bounded entries.

To control the first sum apply contraction separately at each physical x. In a sharp window let m(x) count d∈J dividing x. Inclusion and exclusion bounds the absolute row at x by a constant times

    Σ_{d∈J,d|x} [1 + |T_d| + Σ_{q|x,z<q≤R,dq≤H} a_q² |S_{dq}|]

on supported x in the window and zero outside. The one covers diagonal adjustments. Square using Cauchy with m(x) and Σ_{q|x} a_q²≤4. For e=d or dq the L² norm of the window sum of m(x) on multiples of e is O(H/e). Indeed Σ_{x≤√3 X,e|x} m(x)² ≪ X/e by expanding at most four marked P primes, grouping repetitions, allowing the at most three named factors and summing the bounded reciprocal prime sum. Then use at most 2H/e sites per window and length H per site as in PairRows. Hölder and the row bounds give total cost

    ≪ B² Σ_{d∈J} [(H/d)² + Σ_{q≤R,dq≤H} a_q² (H/(dq))²] ≪ B²H².

Thus D≪B⁴H² and the shared-site correction divided by B⁴H² vanishes along divergent records. If B⁴/E were unbounded, near records would contradict the projected lower bound. This proves the comparison in both directions. There is no assumed cancellation, principal window, RH, GRH or new endpoint allocation. The uniform upper bound for D is the open estimate in another form. The next test is to retain the negative row correction while comparing neighboring cells, since the same physical pair persists across consecutive starts.

## Verification

Lean on Nucleus checks the support and mask algebra, scalar projection and cost margins, and local complex product identities. The integral analysis, prime estimates, counting and running comparison are hand proofs. Run python cells221.py > cells221.csv with NumPy. The script checks mask inclusion against direct label choices, compares the integrated coefficient with half-unit start integration, and directly enumerates disjoint pairs on cells with at most 18 candidate sites. The control shuffles signs while preserving support and geometry. Only the actual signs satisfy the stated cofactor law by construction. Counts use integers, logs and integrals use floating point. The last five columns use normalization by XH² for the start integral. The signed disjoint test can be negative at individual scales. At X=5800,H=320 two unordered pairs have two conflicts. The first four scales had none. Imaginary power is tiny, consistent with the short cell.

The script separately checks X=47176834,H=116631 with sites 58315 times 809 and 811. Their common factors are 5,107,109. Both large factors conflict. Choosing 5 on both sides requires the final subtraction in the expansion, or the forbidden label combination receives coefficient one. Here log X<25 since X<(5/2)^25. The preliminary shortcut X<2^25 was false and was replaced by that rational test. No finite check supplies the uniform bound.
