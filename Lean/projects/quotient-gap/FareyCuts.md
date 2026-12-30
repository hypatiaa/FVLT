# Farey adjacency, optimal signed crossings and the unused rows

[Lean statements](FareyCuts.lean) · [Integer checks](cut_check.py) · [Cases](cuts.csv)

Take the D squarefree sites d coprime to six in (n,H], H = floor(√3 n), in increasing order. Use K(d,e) = 1 + [3n² < 2de ≤ 4n²]. We seek W = Σ μ(d)μ(e)K(d,e) of order O(n) independently of the principal window, RH and GRH. All sums include the constant part of K and the diagonal.

## Which fractions are neighbors?

For d < e put g = gcd(d,e), a = d/g and b = e/g. The [previous construction](VernierFarey.md) gives parents u/a and v/b with av−bu = 1. The mediant t/q has q = a+b and at−qu = 1. Both a and b are odd, so q is even. Any two such mediants have even determinant. No pair of these addresses forms a Farey edge, even when the fractions are consecutive in a filtered display.

When g = 1 the parents are consecutive at the common order H because d+e > 2n > H. When g > 1 the physical denominators cannot have determinant one. The reduced parents are consecutive at order b, which can vary from edge to edge. Sharing a physical endpoint disqualifies two edges from simultaneous use in a matching. A cut between positions of the sorted site list is a different operation again.

## An exact optimum under the no-reuse constraint

Write x_i for the site signs. Globally reverse signs if necessary so T = Σ x_i ≥ 0. This leaves W unchanged. Index signs from zero and let P_j be the sum of the first j signs, including P_0 = 0. When every reduced parent pair is allowed, the maximum number of opposite pairs is (D−T)/2. Each such matching leaves exactly T positive sites unused. Let U_j count them among the first j positions. Then F_j = P_j−U_j is the signed crossing count. A matched pair entirely before the cut contributes zero. One straddling it contributes the sign of its first site. The choice of partners cannot change F once the unused sites are fixed.

**The minimum of max |F_j| over maximum matchings is**

    B = max(−min P, max P − T, ceil(max_{i≤j}(P_i−P_j)/2)).

Necessity follows from 0 ≤ U_j ≤ T and monotonicity. For sufficiency put M_j = max_{i≤j} P_i and let A_j be the number of positive sites after the prefix. Use

    U_j = max(0, M_j−B, T−A_j).

This starts at zero, ends at T, increases by zero or one on a positive site and stays flat on a negative site. Reserve exactly those sites where it increases. Because T−A_j ≤ P_j and M_j−P_j ≤ 2B, we have U_j ≤ P_j+B. Also U_j ≥ P_j−B. Bijection of the remaining positive and negative lists realizes the optimum with no endpoint reuse. This argument is deterministic for any sign string.

For a restriction to coprime physical pairs the formula is a lower bound whenever all minority sites are matched. In the twelve cases the script exchanges partners to realize the bound at fixed order H, verifies determinant one and unique use of every matched site, and checks the unused count. No universal success claim is made for the swap procedure. A separate exhaustive check tries every admissible unused set for every sign string of length at most twelve up to global reversal.

## What the combined signed sum sees

Let R_i = Σ_e x_e K(d_i,e) for 0 ≤ i < D. Append the artificial terminal value R_D = T, representing the constant part only. Write Δ_i = R_i−R_{i+1}. Exact finite summation by parts gives

    matched rows = Σ F_{i+1} Δ_i
    unused rows  = T² + Σ U_{i+1} Δ_i
    W            = T² + Σ P_{i+1} Δ_i.

Every column has a single contiguous extra interval. Including the sentinel costs at most two changes per column, hence Σ |Δ_i| ≤ 2D. This yields 2BD for the matched part, which by itself is useful at linear scale if B is bounded. The exact combined expression is independent of the pairing. Minimizing the peak does not minimize the weighted signed sum. Any proof must retain the dependence of the prefix on the moving product boundaries or supply a separate arithmetic estimate.

## Geometry control

Keep the same squarefree sites and kernel but substitute signs. Pick m sites each from [1.25n,1.30n] and [1.65n,1.70n], taking m to be the smaller population. Both populations are linear for sufficiently large n. In an interval of length L, start with L/3 + O(1) units modulo six. Removing multiples of squares j² with 5 ≤ j ≤ √H costs at most L/4 + O(√H) by telescoping.

Give the lower group positive signs and upper group negative signs. Alternate signs on all remaining sites in their order, starting positive. The imbalance is zero or one. Only lower-lower pairs among selected sites lie in the extra strip. They contribute m² there. The alternating sum on any row interval of the remaining sites has magnitude at most one. The selected-to-remainder strip term is at most 2m in magnitude before doubling. The remainder-to-remainder strip term is at most D−2m. Hence W_control ≥ m²−2D. This is quadratic despite near-perfect balance and unrestricted reduced-parent matching. On the sampled bands the fixed-order coprime matching also succeeds for these controls. This construction deliberately changes the Möbius signs. It is not a counterexample to the arithmetic conjecture.

## Exact checks

| n | Sites | Pairs | Unused | Best peak | Matched | Unused rows | W | Control W |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 900 | 201 | 95 | 11 | 8 | 95 | 159 | 254 | 162 |
| 184020 | 40950 | 20475 | 0 | 124 | −12778 | 0 | −12778 | 7843026 |
| 200000 | 44511 | 22215 | 81 | 154 | −16131 | 11855 | −4276 | 9250884 |

The split shown uses the explicit reserve above. Other optimal reserves need not give the same split. The script also checks W by direct double summation at the listed cutoffs through 2000. The existence of a perfect matching at 184020 illustrates why the remaining task concerns the signed crossing term itself.

Lean checks parity and determinant implications, the order threshold, shared site obstruction, reserve constraints and local updates, the optimality comparison, summation by parts and recombination, control intervals and scalar error accounting. The application to sign strings, the density estimate, and the alternating interval argument are hand proofs. Numerical outputs are finite evidence. Uniform independent cancellation is open.
