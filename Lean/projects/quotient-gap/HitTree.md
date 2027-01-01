# Dyadic hit ownership and prime families

Two independent tests starting from [HitGrid](HitGrid.md). Uniform cancellation remains open. Neither uses a principal window estimate, RH, GRH, randomness or a stopping-time law.

Use f(x)=μ(x) on sites coprime to six and zero otherwise in (n, floor(√3 n)], n a positive integer. Its length N is below n. Put h=ceil(cuberoot n). A hit completes a fresh consecutive run at absolute sum h and resets the counter. The two tests below do not add their budgets.

## A clipped test for hits

Index the band from 1. Pad by zero to the next power of two if necessary. For each aligned dyadic cell (a,b] take the range of the ordinary cumulative sum at cuts a through b inclusive. Let B_L count cells of length L with range at least h.

    p(h) ≤ sum_L B_L.

Hand construction. Give each completed run its smallest containing dyadic cell. It contains the first site of the right child since it meets both children. A singleton owns itself. Thus a repeated cell would force a shared physical site. The prefix values at the two ends of the run differ by h. This gives exactly the hypotheses of HitTree.count. The cells can nest, but we spend only the one mark inside each original disjoint run. Padding the final cell never creates an excursion.

Widths below h contribute zero. Widths L≥h² contribute at most 4n/h² in total by geometric summation. At smaller widths the sufficient tail budget B_L h⁴ ≤ C n L would give p(h)h² ≤ (4+2C)n. This is a conditional maximal excursion estimate. No identification of a range with a fixed-window sum is needed.

The aggregate count can succeed when the sliding fourth moment fails. On a synthetic band of order h³ take h² initial ones and then zeros. At each width L≥h at most h²/L+1 cells meet the ones, giving O(h) across the tree. At dyadic L between h²/4 and h²/2 there are order h² length-L windows of all ones, so the fourth moment divided by nL² grows as h³. This does not describe Möbius signs.

## Prime reversals and the fourth moment

Take every contained window I of length 1≤L<h² and S=sum_I f. Write M=sum_I S⁴ and B=nL². A fresh prime p contributes a minus sign and moves a site from a to pa. In the Fourier pen this changes exp(π i s a) to −exp(π i s pa) for a unit positive parent. Four simultaneous fresh flips preserve the product of signs and dilation changes the interval mask. This symmetry alone gives no termwise cancellation. The full growth rules with support and normalization fix μ by induction, so failure of a particular pairing is no disproof of the estimate.

Use each supported site x once per window. Multiply its distinct prime factors in descending order until the first prefix divisor q reaches L^α. This exists since L≤n for n≥1 and x>n. For L=1 the empty product suffices. Store the exact cofactor a=x/q. The sign equals μ(q)μ(a) and both factors are retained. Each owner q has population r_q and signed sum v_q. Even when the largest prime is small the prefix supplies the spacing

    |v_q| ≤ r_q ≤ 1+(L−1)/q ≤ 2 L^(1−α),   sum_q r_q ≤ L.

The owner depends on L, never on the sign. Sliding windows count correlations, with no matching capacity claimed for their overlaps.

At α=2/3 the pure sum D=sum_I sum_q v_q⁴ is at most 8B since each cube of a population is at most 8L. This reduces the trivial nL⁴ scale for that portion alone. At α=3/4 the pure bound improves to 8nL^(7/4). Within a window,

    |sum_q v_q³| ≤ 4 L^(3/2).
    T = sum_I S sum_q v_q³,     R = M − 4T + 3D.

The ordered terms with four equal owners appear once in 4T−3D and those with precisely three equal owners appear once there as well. R contains only owner multiplicities 2+2, 2+1+1 and 1+1+1+1. These are owner labels, not distinct physical indices.

With x=|S|, y=√L, the inequality 16xy³ ≤ x⁴/2 + 64y⁴ follows by splitting at x=4y. Thus |4T| ≤ M/2+64B. Absorbing this term is legitimate without first assuming a bound on M. In both directions,

    R ≤ C B implies M ≤ (2C+128)B.
    M ≤ C B implies R ≤ (3C/2+88)B.

The residual upper bound is equivalent to the open fourth moment test up to constants. No exponent gain for M follows. The cap even works for rearranged signs. An arithmetic gain must use more than this spacing. The positive 2+2 contribution is 3((sum v_q²)²−sum v_q⁴) per window. Next test its signed combination with the other two patterns using the actual cofactor signs.

## Evidence and limits

[Lean](HitTree.lean) and [replay](HitTree.log) cover disjoint marking given an assignment, range, scale algebra, family bounds given the caps, absorption and both conditional transfers. Construction, prime spacing, expansion, summation and examples are hand arguments. No estimate for W follows unconditionally.

Run each Python script with NumPy and redirect stdout to its matching CSV. Windows use integer cumulative sums or exact updates to family powers. The control permutation preserves the occupied sites and sign counts. The clustered control puts positive signs on the first h² occupied sites then alternates. It preserves support alone.

* [Tree](tree208.py) and [counts](tree208.csv). At n=8000000 the actual 32 hits, including two short ones, have an upper certificate of 160 for all hits, versus over 11000 for short hits in the previous sliding test. Permuted and clustered walks give 41 of 182 and 200 of 261. This improvement is finite.
* [Two thirds](mix208.py) and [data](mix208.csv). At n=1000000 and L=8192 the actual D is 4084624334 against M=17278536184250.
* [Three quarters](triple208.py) and [data](triple208.csv). At the same parameters R=17275112907336 against B=67108864000000. The clustered R exceeds 10^18. Across all 36 rows the full moments agree exactly with [HitGrid data](grid207.csv). The two partitions are alternative measurements.

## Strength audit by disjoint tiling

The proposed fourth moment has a strong necessary consequence. Here is a direct hand proof, with no assumption that the consequence or the antecedent is already known.

Assume M ≤ C n L² at the largest power of two L strictly below h² for every n≥2. For any subinterval of the band, group all contained windows by starting residue modulo L. Within one residue they are disjoint. Some residue costs at most C n L in fourth powers. Use only that residue. At most two end fragments of length less than L remain, including the case of no complete window. Hölder with at most n/L windows gives

    |sum f| ≤ 2L + (n/L)^(3/4) (C n L)^(1/4)
            = 2L + C^(1/4) n / √L = O_C(n^(2/3)).

Here n^(2/3)/2 ≤ L < 4 n^(2/3). Starting at an integer X take n=ceil(2X/3), so X≤floor(√3 n), and repeat below n until bounded. Summing the geometric costs proves the same bound for F(X), the full prefix of μ restricted to integers coprime to six. For the ordinary prefix use exactly

    sum_{m≤X} μ(m) = F(X) − F(X/2) − F(X/3) + F(X/6).

The four physical classes are disjoint by divisibility by 2 and 3 on squarefree support. Thus the proposed estimate would imply a zero-free half-plane Re(s)>2/3. Indeed partial summation makes the Möbius Dirichlet series holomorphic there by the absolutely convergent integral of s times the prefix against x^(−s−1). Its product with ζ is 1 for Re(s)>1 by divisor inversion. The identity extends off the pole at 1 since ζ continues there by s/(s−1) minus s times the integral of the fractional part of x against x^(−s−1) from 1 to infinity. This implication neither assumes RH nor proves the antecedent impossible. A prefix bound by itself gives no reverse estimate in this calculation.

A proposed recursion over small primes has not established uniform contraction. The proposed strict comparison L/p < p^(−1/3) ceil(cuberoot(floor(n/p)))² fails at n=126, p=5 and dyadic L=32<36. The left side is 6.4 and the right is 9 divided by the cube root of 5. There is also an edge issue. For a supported example take n=68 and child 115 mapping to 23, outside (13,floor(√3·13)] despite 115≤floor(√3·68). A uniform transfer must budget these end fragments as well as repeated exclusions of the same prime. No recursive contraction is used above.
