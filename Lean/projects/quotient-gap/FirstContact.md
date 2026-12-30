# One distance budget across successive widths

[Previous ratio experiment](RatioCycle.md) · [Lean](FirstContact.lean) · [Nucleus replay](FirstContact.log) · [Cases](contact.csv) · [Exact reproduction](contact_check.py)

**Result.** A single sweep of all doubled widths changes the full ordered form by at most 32n and has boundary energy at most 512n. This holds even on the previous ratio remainder. The self-interaction of very isolated sites in the original band is also O(n) at the fourth-root radius. The mixed and remaining terms still need signed control. No original W bound, principal-window estimate, RH or GRH is used.

## What counts as isolated

Let V consist of the squarefree integers coprime to six in (n,√3 n]. Start with any subset S of V, retaining its Möbius signs f. Use K(a,b)=1+[3n² < 2ab ≤ 4n²] and W(f)=Σ K(a,b)f(a)f(b) over ordered sites, diagonal included. Empty and singleton starts require no matches.

Freeze each distance d(x) to the nearest other member of S, regardless of sign. A site is isolated at radius h when d(x)>h. At powers of two h=1,2,4,... allow an unused anchor x with h<d(x)≤2h to pair with an unused opposite site at distance at most 2h. All sites are odd, so each anchor first becomes eligible exactly once. Delete both, recording no further credit for either one. The stricter variant requires the partner to be in the same distance class. This is a choice of admissible matches, not a theorem about arbitrary later partners.

## Linear span, even across widths

Each selected arc i has integer length l_i between d_i and 2d_i, where d_i is its anchor distance. Center a real interval of radius d_i/2 at its anchor. Distinct intervals have disjoint interiors since the center distance dominates both d values. The band has width less than n and d_i≤n. Thus the charging intervals fit in length 2n, and Σ l_i ≤ 4n across the entire sweep.

Set g to zero on pairs and f elsewhere. The prefix R(t) of f−g is a signed sum of indicators of the half-open arcs from smaller to larger site. Its magnitude is bounded by their unsigned depth P(t). Summing over integer t gives Σ P(t)=Σ l_i.

Each cut floor(c n²/a) with c=3/2 or 2 takes any one value at most twice on integer rows in S. For a<b the real readings differ by c n²(b−a)/(ab) ≥ (b−a)/2. The constant part of the kernel drops out because f−g has total zero. Hence the row response B is the upper prefix minus the lower prefix, with Σ |B| ≤ 4Σ l_i ≤ 16n. Symmetry as in [EdgeFilter](EdgeFilter.md) yields

    W(f)−W(g) = Σ (f(a)+g(a)) B(a),     |W(f)−W(g)| ≤ 32n.

## Energy without a logarithmic factor

For each arc [a,b) of length l, take every intersecting arc of length at most l. Its anchor lies in [a−l,b+l] and its charging radius is at most l/2. Those disjoint charging intervals fit in a region of length 4l. The sum of the shorter arc lengths is at most 8l. This bounds the total intersection length charged to the longer arc. Sum over all longer arcs and double to include both orders, allowing ties in the upper bound. The intersection identity gives

    Σ_t P(t)² = Σ_{i,j} length(arc_i ∩ arc_j) ≤ 16Σ_i l_i ≤ 64n.
    Σ_a B(a)² ≤ 8Σ_t P(t)² ≤ 512n.

These bounds do not depend on the number of widths. If distances are recomputed after each sweep, the intervals need only be disjoint within one sweep. For k productive sweeps the same arguments give the weaker costs 32kn and 512k²n by telescoping and Cauchy. Endpoint disjointness persists across all sweeps.

## Two arithmetic checks on the original band

**A thin tail.** For integer H≥96, write I for the sites isolated at radius H in V. Except for at most one site within H of the right end, each such site is followed by H integers containing no eligible site. These blocks are disjoint. Each has at least H/3−2 candidates coprime to six. Prime squares with 5≤p≤H/48 exclude at most H/4+H/48 candidates by Σ_{k≥5} 1/k² ≤ 1/4 and one rounding unit per prime. At least H/24 candidates per block therefore have a square factor with prime >H/48. Up to 2n there are at most 2n/floor(H/48) ≤ 192n/H such integers by summing over all larger square divisors. Thus

    (#I−1) H² ≤ 4608 n.

For H=max(96,ceil(n^(1/4))) this gives #I=O(√n), hence the isolated self-term is O(n) even in absolute value. The mixed term with the rest cannot be discarded. The sieve argument fails for a thinned S because a missing site may have been consumed earlier. For arbitrary S simple spacing only gives #I ≤ 1+n/H. The experimental diagnostic uses ceil(n^(1/4)) without the minimum of 96 and reports the counts directly.

**Closed triples.** Under the stricter two-anchor rule a positive fraction of the original sites must survive a single sweep. Require a,a+6,a+12 to be eligible with no other eligible sites from a−13 through a+25. Each distance is 6 and each triple member can only pair within the triple. At least one survives. To see these occur with positive density, impose a ≡ 1 mod 6 and for each other offset j in the indicated range impose a ≡ −j modulo a distinct prime square with prime above 100. The Chinese remainder theorem gives one progression. Its prescribed primes divide none of the three targets. Among its terms inside the band with fixed margins, other prime squares spoil at most a fraction 3Σ_{k≥5}1/k² ≤ 3/4 plus a vanishing rounding error from O(√n) progressions per target. Distinct starts can be taken disjoint. This obstruction does not extend automatically to the one-anchor or refreshed rules.

## The residual

Every deletion preserves M=Σ f. If a final unrestricted completion pairs until one sign is exhausted, then M² ≤ W(g) ≤ 2M². A uniform linear bound for that completion needs |M|=O(√n). The unrestricted completion also forfeits the span guarantee. Under the restricted rules mixed signs can survive, leaving the signed strip term open. Neither counting isolated sites nor the linear change bound proves absolute cancellation.

## Reproduction

Run python -B contact_check.py beside grid_check.py. The optional prior=2048 rebuilds the previous ratio selection from the same integer comparisons. Distances are then measured only on survivors. The both and one policies scan in increasing site order, choosing the nearest admissible opposite and breaking ties to the left. Refresh repeats the one policy until stalled. Complete adds unrestricted pairs to the one policy in increasing sign-list order. Each policy is an independent run. The table also separates the initial isolated self-term and the mixed term with both orientations.

At n=1000000 the ratio remainder starts at 11250 sites, W=−128391 and M=58. At radius 32 only two are isolated. Their self-term is 1 and the mixed contribution is 646.

|Policy|Deleted pairs|Remaining|Total length|Boundary energy|W(g)|
|---|---:|---:|---:|---:|---:|
|Both|1152|8946|2436|28|−128383|
|One|1283|8684|5852|70|−128343|
|Refresh, seven productive sweeps|1541|8168|15624|216|−128157|
|Unrestricted completion|5596|58|84894666|335536145|3364|

Lean checks the finite inequalities for interval separation, packing, symmetric intersection sums, sampling, energy and transfer, triple parity, tail arithmetic and the sign floor. The geometric assembly, sieve, CRT construction and computational examples are separate. No claim of a uniform signed residual estimate is made.
