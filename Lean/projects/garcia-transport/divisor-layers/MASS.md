# García prediction mass and prime directions

## Why the signs line up

Let w be the Möbius weight times the product of q/(q+1) over distinct prime factors, zero off positive integers coprime to 6. Write C_j(p) for the sum of w(a)(2/p − 1/a) over p/2 < a < p with gcd(a,j)=1. A wire at height n with filter d has value w(n)C_d(n). These are the fixed-height García quantities.

Choose a subset S of the distinct prime directions of squarefree n coprime to 6, with j their product and p=n/j. The mixed difference uses the unfiltered wire minus the filtered one at each direction. Lean proves the following signed identity under the validity and coprimality hypotheses in signed_cell.

    (−1)^|S| mixed(n,1,S) = w(n) C_j(p) ∏_{q in S} 1/(q+1).

Each prime flips the Möbius sign exactly once. Inclusion–exclusion flips it back. All coefficients at n have the same sign, unless zero. The cores can still differ in sign. This identifies where to look for compensation and rules out an argument relying on alternating coefficients alone.

## What the recurrence buys

Use the shortest descending prefix Q of primes whose product R has R² ≥ n. The proper-face forecast uses the remaining factors as its base filter. Expanding that base filter leaves exactly the subsets S that do not contain all of Q. Indeed the full wire expansion sums all subsets, and the omitted mixed difference expands into precisely the supersets of Q. This also follows by distributing each factor I − Δ_q for the complementary primes, where Δ_q subtracts the q-filtered value. Unique factorization gives one entry per (j,p) across a set of squarefree heights.

For 1 ≤ K ≤ X keep j ≤ K. Freeze each core at an integer b with 1 ≤ b ≤ p and p−b ≤ √p. Write Z for the resulting signed sum and T for the aggregate proper-face forecast. Summing absolute costs gives

    |T − Z| ≤ X/K + 24√X.

For j>K each term costs at most 1/j and there are at most floor(X/j) slots. For j≤K freezing costs at most 3/(j√p) per slot. Both arguments allow arbitrary subpopulations of valid slots. K=ceil(√X) gives a 25√X error budget. Transferring back to actual wires on (a,X] costs at most another 2(√X−√a) by Multi.signed_transfer. No principal-window bound enters these estimates.

At fixed (j,b) the frozen sum is C_j(b) times the positive attenuation times the sum of w(n) in that block. A bound on the total of these signed blocks is still needed. Z includes j=1, so removing the large products cannot settle that estimate. The principal window and independent cancellation remain open in this argument.

## Masked prediction experiment

masked.py fixes the block rule before scoring. For t=floor(√p) take the latest anchor among t² and t²+t at or below p. Predict from smaller filter products and anchored cores, then reveal the proper-face forecast. Shared arithmetic data make this a deterministic JEPA-inspired masking check. It does not train a network or supply independent samples. The script also computes discarded terms separately for auditing. It uses floating-point prefix sums.

Across seven disjoint dyadic bands ending at 2^16 through 2^22, the 58,713 selected heights are squarefree with all primes above 19 and no q²>n. Frozen orders zero and one reinforced in every band. At X=4,194,304 the 33,469 forecasts summed to 1.708284 against 1.868828 absolute. Frozen orders contributed +0.680543, +0.912540, and −0.001747. The frozen total was 1.591336. Its squared error divided by target squared energy was 0.009082. Shuffling occupied anchor core values within each j over 100 permutations gave signed RMS 1.613357, close in size to the unshuffled total. That control measures scale only. The test does not establish exceptional predictive power for the aggregate or any asymptotic growth law.

## Verification scope

Mass.lean imports Multi from [the divisor layers project](https://github.com/hypatiaa/FVLT/tree/48ba2415f25412fcab57402d8bc65265fc9110eb/Lean/projects/garcia-transport/divisor-layers). Compile beside Multi with its dependency chain using Lean 4.35.0 and the Mathlib commit in mass.log. Nucleus compiled and kernel-checked Mass and reported standard axioms only for all 18 theorems. Run python masked.py with NumPy to regenerate results.json.

Lean verifies the expansion, signed identity, positive attenuation, block factorization, and both cost estimates separately. The reindexing from the adaptive subset population into the slots and combination of the bounds above are written arguments. Lean does not verify the Python run or bound the surviving signed block sum.
