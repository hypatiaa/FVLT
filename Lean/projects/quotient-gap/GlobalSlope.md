# Global autocorrelation and signed area

**Open** — a uniform linear estimate for the actual Möbius form. No principal-window estimate, RH, GRH or original cancellation bound is used. The [previous slope identity](WeilAnalogue.md) motivates this calculation. The geometric and asymptotic arguments below are hand proofs. [Lean](GlobalSlope.lean) checks the finite identities and conditional inequalities specified below.

## A fixed scale with bounded fringe

Take integer n ≥ 1. V consists of squarefree sites coprime to six in (n,√3 n]. Use g=μ on V or set some entries to zero after disjoint removals. Put M=Σg and

    W(g) = M² + Σ g(a)g(b) [3n² < 2ab ≤ 4n²].

All pair sums are ordered. Set x_a=log(a/(3^(1/4)n)), h=log(4/3)/2, d=|x_a+x_b|. The two product boundaries are impossible by coprimality with six. For w>0 let U and V' count signed masses of original and reflected points in (s,s+w]. By interval intersection and polarization,

    C(w) = ∫ ((U+V')²−(U−V')²)/4 ds = Σ g(a)g(b) (w−d)₊.
    A(t) = t M² + C(h+t) − C(h).

The error A(t)−tW is supported on h<d<h+t with per-entry cost at most t. For t=1/(8n), the lower fringe in row a runs from (3n²/2a) exp(−t) to 3n²/2a and the upper from 2n²/a to (2n²/a) exp(t). Their lengths are below 1.5nt and 4nt respectively since exp(t)−1 ≤ 2t for 0≤t≤1/8. Each contains at most one integer. There are at most n rows. Thus

    |A(1/(8n)) − W/(8n)| ≤ 1/4.
    |A| ≤ B implies |W| ≤ (8B+2)n.

At t=1/(8n²) the same lengths in product space are below 1/2 and 1 respectively. The lower boundary is integral or half-integral, the upper integral. The fringe is empty. These reductions are reversible. Boundedness of the corrected increment at the first scale still needs independent proof.

## A single path for the entire form

Start at (0,0), move vertically by M, then scan increasing real positions. For each b add vertical displacement g(b) at 3n²/(2b) and −g(b) at 2n²/b. For each a move horizontally by g(a) at a. End by moving vertically by −M and horizontally by −M. At a the height is precisely M plus the strip sum for that row. Consequently ∫ y dx = W, including self-intersections with multiplicity. This uses clockwise positive area.

For a consecutive segment with displacement (x,y) and integral l relative to its own start use score 2l−xy. A single axis step scores zero. Joining it to a segment of displacement (u,v) and integral r adds y*u−x*v to the two scores. This yields twice W at the root. Every ordered vertical-horizontal interaction enters at its unique first common ancestor. The two boundaries encode entry and exit of one site. They create no matching credits. In particular a positive or negative contribution at one level cannot be spent again as a pair at another.

For original weights f, terminal weights g and R=f−g, symmetry also gives W(f)−W(g)=RᵀK(f+g) for K=1+strip. Thus a bound for a selected remainder alone leaves a real obligation. The full path includes that difference automatically.

## Why a common positive envelope is too expensive

Suppose D is positive semidefinite and zᵀDz ≥ |zᵀKz| for every real zero-total z on the full V. Then tr D is at least a constant times n log n for all sufficiently large n.

Choose increasing x_i in (1.06n,1.10n) and decreasing y_j in V with thresholds t_j=3n²/(2y_j) interlaced as t₁<x₁<t₂<x₂<… in the same interval. Here x denotes an integer site, distinct from the log coordinate above. The y sites lie in a disjoint interval. The upper boundary is inactive across the two sets. The symmetric restriction of K has off-diagonal blocks T and its transpose with T_ij=1+[j≤i]. Its diagonal blocks may be arbitrary symmetric matrices.

There are linearly many such pairs. Partition the interval into full bins of length 2,000,000. Use the first half for t and the second for x. The inverse map t ↦ 3n²/(2t) has absolute derivative above one there. In each candidate interval select an open subinterval of length L=1,000,000. These subintervals are all disjoint. At least L/3−2 integers per interval are coprime to six. Multiples of squares of primes from 5 through 10,000 remove at most L/4+10,000 by summing L/j²+1 over all integers in that range. More than 70,000 candidates remain. Over all intervals together at most 2n/10,000 integers can be hit by larger prime squares by summing 2n/j². Thus at most 2n/(10,000·70,000) bins fail among floor(n/50,000,000) bins. Keep a power of two m=2^k of surviving bins with m proportional to n.

On each aligned dyadic interval of length H=4q from 4 through m use quarter signs ++−− on the x copy and +−−+ on the y copy, divided by √H, zero elsewhere. Call these u and v. Each family is orthonormal. Nested first-family vectors sum to zero inside a constant half. For the second family the smaller vector sums to zero even on each of its own halves, covering the immediate-child case. The two copies have disjoint support.

The constant part vanishes. Prefix sums of the second pattern sum to q² on its first half and −q² on its second. Hence uᵀKv=2q²/H=H/8. Testing D−K on u+v and D+K on u−v and adding gives uᵀDu+vᵀDv ≥ H/4. The orthonormal trace budget therefore satisfies

    tr D ≥ Σ_levels (m/H)(H/4) = m(k−1)/4.

Applying the triangular matrix as a quadratic form on just one copy would erase its skew part. This proof needs the two distinct populations. Orthogonal tests are diagnostics, never disjoint arithmetic matches. The obstruction concerns simultaneous two-sided domination on all zero-total vectors. It leaves open an estimate using actual arithmetic signs or a different global inequality.

## What was checked

[Replay](GlobalSlope.log) covers polarization, interval overlap, hinge and aggregate fringe algebra, conditional transfer, path merge and closing algebra, quarter-sum algebra, two tests, conditional trace summation, and the previous terminal identity. Packing, the identification with the integral, and orthonormality are hand arguments. [Sage](slope_sage.py) checks Gram matrices and prefix sums through m=512. The FVLT multiscale signed energy readout gives width-two energies 8 and 0 for the two length-four patterns despite equal totals and diagonal energies.

[Cases](slope.csv) from [Python](slope_check.py) use exact integer row sums, merged area scores and interlacing. A and fringe counts use floating logarithms with an independent sweep of both energies through n=10,000. At n=1,000,000 the full sum is −115046 and the ratio2048 remainder gives −128391. The difference is +13345. The full population contains an interlaced block of size 8192 per side. Finite data imply no uniform bound.

The next arithmetic test is the signed sum of the merge determinants on the actual two reciprocal boundaries, including the closing steps. Taking absolute values before summing can discard precisely the interference under investigation.
