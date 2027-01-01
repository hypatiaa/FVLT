# Fourier readings over disjoint cuts

[PoolCut](PoolCut.md) · [DiagStrip](DiagStrip.md) · [TurnCost](TurnCost.md) · [GapMean](GapMean.md) · [Lean](GridPen.lean) · [Replay](GridPen.log) · [Integer test](grid238.py) · [CSV](grid238.csv)

**Hand estimate using Ramachandra (11).** At a single grid depth the reciprocal spacing penalty of PoolCut disappears after summing over the actual disjoint cells. This permits the full distance range and local phase choices. It is an aggregate result. It does not give the same relative saving for every cell.

## Statement

Let X be sufficiently large, L=X^ℓ with 0.33≤ℓ≤0.67 and P=X^p with

    0.21(1−ℓ)+0.001 ≤ p ≤ ℓ.

Take at most O(X/L) disjoint cells in (X,floor(√3 X)], each split at b into (b−l,b] and (b,b+u] with 0≤l,u≤L. This includes the clipped grid of TurnCost at any one eligible depth. Let f(n)=μ(n)1_{(n,6)=1}. In cell C for gcd m define

    V(C,m,T,v) = Σ f(x)f(y) exp(π i v(y−x)),

over left x and right y with gcd(x,y)=m and (y−x)/m≤T. For λ=(log X)^(1/6),

    Σ_C Σ_m sup_{T,v} |V(C,m,T,v)| ≪ XP exp(−0.85 λ),

where independently for each term 0≤T≤2P and dist(mv,(1/6)ℤ)≤X^0.0001/P. The effective cofactor turn mv/2 is close to a multiple of 1/12. In particular all physical v=a/6 are covered. The factor m in the neighborhood condition matters. At P=L all distances fit. At L=X^(2/3), PoolCut gave a relative saving per cut through P=X^(1/3). Here the full grid reaches X^(2/3) even after taking absolute values separately by gcd.

Each original pair belongs to one cell and gcd at this depth. Many pairs can involve the same site. These are correlations, never separate claims to matching capacity. Summing across depths would require the variation accounting of TurnCost.

## Preserve the original pen

Write x=mr, y=ms. As in PoolCut, for f(m)≠0 the weight is μ(r)μ(s)1_{(rs,6m)=1} with (r,s)=1. The two prime reversals from each prime in m multiply to +1. Write mv=a/6+δ with a integral. The phase is the product of the opposite rational waves on r and s and exp(π i δ(s−r)). On the units 1,5,7,11 modulo 12, use the four real character rows

    + + + +
    + − + −
    + + − −
    + − − +

extended by zero. These are the principal character, the signs modulo 3 and 4 on the units, and their product. By orthogonality each rational wave expands with coefficients of modulus ≤1, for either orientation. The resulting 16 terms are a constant cost independent of a. Keep each character inside its signed average.

For each χ use [Ramachandra, pp. 315–316, (8)–(11), Remark 5](https://doi.org/10.4064/aa-31-4-313-324) with F=1/L(s,χ), all other factors 1. The [scan](https://matwbn.icm.edu.pl/ksiazki/aa/aa31/aa3142.pdf#page=2) has SHA256 f4a3ee006211ffb885cc6a716a45e04d4a747e16ae7f3507ce27f19651d42fa0. Reciprocal powers are allowed. The coefficients are μχ. The principal reciprocal is regular at 1 by the simple pole of ζ and the two nonvanishing local factors. Nonprincipal series are analytic nearby by partial summation of bounded character prefixes and positive at 1 by grouping each period. The middle two rows give positive paired differences, the last gives 1/x−1/(x+4)−1/(x+6)+1/(x+10)>0 at x=12k+1. Hence the local contour vanishes. With B=12/5 and ε=1/300, unit cells give for large integer Z and integer 1≤W≤Z

    Σ_{Z≤k<2Z} |Σ_{k<j≤k+W} μ(j)χ(j)|² ≪ Z(W² exp(−(log Z)^(1/6))+Z^0.34).

Only four fixed characters occur. This is an external unconditional input, without any varying-modulus estimate.

## Cutoffs and shifts

Set E=exp(0.85 λ), Q=floor(X^0.0005), H=floor(P X^(−0.0003)). Keep m between L/(PE) and LE/P. By the two tail counts in PoolCut, with 2P in the lag condition, the discarded cost is O(LP/E) per cell. Expand coprimality by Σ_{q|r,s} μ(q). Terms q>Q cost O(P²/Q) per central m and cell since q≤2P. For q≤Q squarefree and prime to 6m average the two signals independently on the original cofactor grid over 1≤i,j≤H. Each signal has the form

    g(n) = 1_{q|n} 1_{(n,6m)=1} μ(n)χ(n).

Move the shifts onto the kernel by changing variables. Changes of its support cost O(HP/q) per q since every row and column is an interval, with O(P/q) lines on multiples of q in the enlarged neighborhood. Changes of phase on the common support cost O(X^(−0.0002)(P/q)²) by |exp(π i δ(i−j))−1|≤π|δ|H. The rational waves were already included in the signals. After summing q, m and cells these errors and the large-q cost are

    ≪ XP E (X^(−0.0003) log X + X^(−0.0002) + 1/Q).

All estimates hold for arbitrary local choices. No assumption on the choice of the maximizing cutoffs or phases is needed.

## Pool only the actual endpoints

Apply 2|ab|≤|a|²+|b|² to the two signed averages with the original support. Each degree is ≤2P. Charge O(P) times the squared averages at n with mn in the actual half being used. For fixed m these endpoint sets are disjoint across the grid. Enlarging every cell to a full neighborhood of radius 2P before summing would lose this property. The means may inspect overlapping intervals, but their starts n enter only once for fixed m and side. For variable rational waves use all four characters as a common nonnegative upper bound.

On a dyadic block M≤m<2M clipped to the central range write R=X/M. The exact expansion for n>0 is

    g(n)=μ(q)χ(q) Σ_{qd|n, rad(d)|6mq} χ(d) μ(n/(qd))χ(n/(qd)).

This follows by multiplying the PoolCut convolution by χ(n). Its large-d tail d>Q has squared energy summed over q per cell and m at most O_ε(X^(2ε)(P log X/√Q+Q)), as in PoolCut. Here the original support also satisfies |n−b/m|≤2P, which may be used for this local tail only. The absolute Rankin estimate is unchanged. Taking ε=0.00001 and multiplying by O(P), O(X/L) cells and O(LE/P) divisors costs o(XP/E).

For d≤Q use weighted Cauchy as in PoolCut, paying 1+log Q times Σ_d d |B_{qd,χ}(n)|², where

    B_{a,χ}(n) = H^(−1) Σ_{n/a<j≤(n+H)/a} μ(j)χ(j).

The varying divisor mask can now be dropped. For fixed m sum over actual endpoints and extend once to all n comparable to R. Integer starts floor(n/a) repeat at most a times, with two possible lengths W. For a≤Q² the dyadic scales Z comparable to R/a obey

    X^0.398 ≤ Z ≤ X^(1−ℓ+p+0.001),    X^(p−0.0014) ≤ W ≤ Z.

Indeed XP/(LE) ≪ R ≪ XPE/L, and H/a is at least a constant times X^(p−0.0013). The stated margins give 0.17(1−ℓ+p+0.001)<p−0.0014 and 0.857^6<0.398. As in PoolCut the normalized energy is O(R exp(−0.857 λ)/a²). Summing d/(qd)² costs O(log X). The number of m in the block is at most M, so the relevant scale is MR=X. There is no single-cut spacing penalty. With O(log X) blocks the total is O(XP (log X)³ exp(−0.857 λ)), absorbed by the stated bound.

## Ranked transfer and limits

At P=L, v=0, T=2L, summing over m gives the product A_C B_C of the signed half sums. Thus Σ_C |A_C B_C| ≪ XL exp(−0.85 λ). For the K highest reversals in TurnCost, d_C²≤|A_C B_C| gives

    B_k ≪ √(KXL) exp(−0.425 λ).

At K comparable to X^(1/3) and L comparable to X^(2/3) this is still of size X times a subpower saving. The desired scale is X^(2/3). The zero-phase product alone can also be studied by separate half energies. The extra content here is the absolute sum over gcd families with local cutoffs and phases. No bound of order LP exp(−0.85 λ) per exceptional cell follows.

A cross-check on actual resets recovers GapMean's existing rate. Partition the integer line into blocks of length J=floor(h/4), h=ceil(cuberoot X). Every completed run contains whole blocks whose absolute sums total at least h−2J. For any fixed offset these blocks are disjoint across runs. Sum over all J offsets. Each contained block start appears once, so p(h)J(h−2J) is at most the sum of absolute length-J readings. Cauchy and (11) on the principal character give p(h)h ≪ X exp(−λ/2). This does not improve GapMean. No stopping hypothesis, original estimate, principal window, RH or GRH enters.

## Replay and next test

Ten Lean declarations on Nucleus cover character reconstruction, positivity for the fourth row, phase and displacement algebra, disjoint pooling, energy and exponent budgets. The analytic estimates, grid application and hit transfer are hand arguments. Run python grid238.py for 24 finite cases. It checks the 16-channel reconstruction on every pair of units, all twelve rational orientations, conjugacy, masks and physical uniqueness. With z=exp(π i/3), lag parity permits exact integer coordinates i+jz. The last four columns give the largest squared norm among individual families, the smallest winning a and the coordinates. The zero columns give total and sum of absolute family readings. At X=32768, L=P=1024, the actual 1,107,964 pairs give −494 and 5544 respectively. The shuffled control gives −40 and 5568. The finite tests do not cover continuous detuning or asymptotic rates.

Next test whether the signs between gcd families improve the ranked reversal bound before taking absolute values. The arithmetic cost is concentrated in that signed product and the coarse first moment remains a separate obligation.
