# How many linear measurements can remove the large strip directions?

**Result for arbitrary real inputs on the actual full support.** Fix any desired operator bound C. To bound the product strip on the common kernel of real linear measurements requires at least a constant times x measurements at scale x. The constant may depend on C. Conversely O(x) bin sums give bounded error. This rules out a uniform operator argument with sublinear rank. The Möbius vector is one specific input, so the signed problem remains open.

## From disjointness to dimension

The [candidate code argument](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/Bezout.lean#L16-L35) uses disjoint supports and a rank calculation to control a combined deficit. Here we test how many independent directions survive after imposing linear conditions. The [earlier triangular test](GlobalSlope.md) concerns trace domination. This version uses two intervals where both internal strip matrices vanish and counts the dimension on which the signed form is large.

Let V consist of the squarefree integers coprime to six in (x,√3 x]. Put H(a,b) = [3x² < 2ab ≤ 4x²]. This includes x=n for the full problem and x=n/p for each [large common prime](PrimeDescent.md) before refresh. The product decisions are identical after scaling both sites back by p. On zero-total vectors the forms with kernels H, 1+H, and H−1/3 agree. In particular the [successive conductor differences](SuccessiveClock.md) on the exact parent clock sum to the last kernel on these entries.

Use left sites a in (x,1.05x) and right sites b whose threshold t=1.5x²/b lies in the same interval. Right sites lie in (10x/7,1.5x). Products on the left are below the strip and on the right above it. Cross products never meet the upper boundary. Only the comparison t<a matters.

## There are linearly many alternating sites

Pack consecutive cells of length 120 into the open left interval, omitting the end cells. In the first open half ask for a right threshold, in the second for a left site. A successful cell supplies t_i<a_i<t_{i+1} when ordered among successes. There are x/2400+O(1) candidate cells.

Each left slot of length 60 has at least 19 integers coprime to six. Each right slot has inverse image length at least 60·1.5/1.05² > 81, hence at least 26 integers coprime to six. The preimages are disjoint. In an interval of length B at this scale the number coprime to six but not squarefree is at most

    (B/3) Σ_{j odd, j≥5} 1/j² + O(√x) ≤ (B/3)·0.14 + O(√x).

Indeed a bad integer is divisible by a prime square with prime at least five. For each such prime count the multiples with cofactor coprime to six, with bounded rounding cost per prime. The odd sum is at most 1/25 plus the integral of (5+2t)⁻² from 0 to infinity. Apply this estimate once to the whole left interval and once to the whole right interval. Their lengths per candidate cell are at most 120 and 180 on average up to bounded end effects. The failed fraction is at most

    0.14 (120/(3·19) + 180/(3·26)) + o(1) < 0.63.

Thus the number h of successes is at least x/8000 eventually. This proof uses the full support. Refresh can delete the required sites.

## Both signs survive low rank

Take 4k successive successful cells per test. In order retain k right sites, k left, k right, k left, using just one of the two sites in each cell. Assign left group values a,−a and right group values b,−b. The cross matrix between groups is [[1,0],[1,1]]. Its mixed sum is k²ab. The ordered form doubles this. Different tests have constant cross rectangles, so their mixed sums vanish. The two sides separately have zero total.

Choose b=a throughout or b=−a throughout. For m=floor(h/(4k)) disjoint tests with coefficients a_i we get two m-dimensional spaces with

    energy = 4k Σ a_i²,       form = ±2k² Σ a_i².

If r<m linear readings are fixed, their restriction to either space has nonzero kernel. This gives a quotient of +k/2 and another of −k/2 invisible to all readings. The statement is about the compressed form, without claiming these test vectors are eigenvectors of the whole matrix. Taking any fixed k>2C proves the required linear lower bound on r. Complex readings count as at most two real ones. In particular a bounded sum of conductor operator norms on that kernel would contradict the quotient by the triangle inequality.

The same argument applies to the block diagonal sum over the selected primes, using only n^0.55 < p ≤ n^0.75. All cofactor scales there grow. The sum of n/p in this range is ≫ n by the elementary log-weighted prime estimate in [PrimeDescent](PrimeDescent.md), since the difference of weighted sums is 0.20 log n + O(1). The disjoint block dimensions therefore add to order n. This direct sum concerns the within-prime terms only. For the full matrix the separate x=n construction already gives the result.

## A constructive upper bound and arithmetic experiment

Partition integer addresses starting at floor(x)+1 into bins of b consecutive integers. Replace each address by the first integer of its bin, keeping the signed bin sum as a linear reading. For a fixed site a and its rounded address a₀, a decision at threshold c x², c in {1.5,2}, changes only for partners y in

    c x²/a < y < c x²/a₀ + b.

This interval has length at most 3b because a,a₀>x and a−a₀<b. Both thresholds together affect at most 6b entries per row. The error matrix is symmetric. Charging 2|uv| ≤ u²+v² gives absolute quadratic error at most 6b times the squared norm. The constant part is exact. On the kernel of the bin sums the coarse form vanishes. This provides O(x/b+1) probes at cost 6b and matches the lower order in x at fixed tolerance. For actual survivors at fixed b the error is O(n). The coarse signed form still needs independent control.

At n=900 the full support supplies the ordered groups (1349,905,1339,913) and (1327,923,1315,935). Sage on Nucleus checked the two compressed form matrices ±2I and Gram matrix 4I. At n=1000000 the refreshed population gives 2820 interlaced pairs by direct search. Four tests with k=176 therefore admit both ratios ±88 even after three real readings. These are synthetic coefficients on surviving sites. The actual refreshed signs yield W=−115902. Width 30 gives −115199 with error −703 on 20861 occupied bins.

[Table](rank70.csv) · [Reproduce](rank70_check.py) · [Lean](ProbeRank.lean) · [Nucleus replay](ProbeRank.log)

Run python rank70_check.py beside grid_check.py. The column p=1 denotes the whole band. Larger p denotes the first prime above √(2n), using the root survival decisions. The code checks both signs of a linear combination of up to four tests when available. It checks the rounding bound separately on the true arithmetic signs. Probe vectors are diagnostic, never additional endpoint matches. No original estimate, principal window, RH or GRH is used.

Lean checks contrast algebra, normalization, the finite sum, the linear kernel lemma, the conditional cost inequality, the endpoint inequality and restoration. The density argument, construction of the compressed spaces, arithmetic applications and geometric rounding count are hand proofs.
