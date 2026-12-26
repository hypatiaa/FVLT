# Isolated vertices in the filtered cofactor prefix

For integer X ≥ 0 let I(X) count the degree-zero vertices in the full single-prime exchange graph. A vertex is a squarefree integer n in [1,X] coprime to 30·91·209. The permitted exchanges replace one prime factor by an unused eligible prime of opposite quadratic character modulo five, keeping the product at most X. Count the unit when present.

**Result.** I(X) ≤ √X, strictly for X > 1. I(0) = 0 and I(1) = 1. This is a mathematical proof using an explicit published bound and a finite computation. Lean checks the implication from two stated inputs. Neither input was proved inside Lean. No principal window, RH or GRH is used.

## The arithmetic reason

Order the eligible primes starting with 17 and 23. Write j(p) for the one-based rank. If p divides an isolated n, every smaller eligible prime of opposite sign divides n. An absent one could replace p and decrease n. For any such smaller prime q of opposite sign, the same rule applied to q forces all earlier primes of the other sign. Thus n contains every eligible prime up through q, as well as p.

The needed rank condition says that either j(p) ≤ 2 or some earlier opposite q has j(p) ≤ 2(j(q)+1). Consequently j(p) ≤ 2ω(n) for every factor p. If K is the largest number of prime factors in any isolated vertex at this cutoff, all isolated vertices are distinct subsets of the first 2K primes, since they are squarefree. There are at most 4^K subsets. A vertex attaining K costs at least 17^K, so I(X)^2 ≤ 16^K < 17^K ≤ X for K > 0. If K = 0 only the unit can occur. Lean uses the largest prime in the union of the supports instead of maximizing K.

## The two external inputs

1. **Balance49.SieveInput.** Ranks49.cpp enumerates eligible primes through 8,000,000,000 with a segmented odd sieve. At every rank it checks the bound using the last opposite prime, assigning rank zero when absent. From rank 100 onward each sign accounts for between one third and two thirds of each prefix. VerifyRanks49.cpp uses the independent primesieve library and the length of the terminal run instead. Both passes counted 367,783,647 primes, with 183,889,030 positive and 183,894,617 negative. The minimum of three times the smaller count minus the total from rank 100 onward was 43.

2. **Progression49.GroupedAP.** For x > 8,000,000,000 take B = x/(4 log x). By [Bennett, Martin, O’Bryant and Rechnitzer, Theorems 1.3–1.4 and (1.10)–(1.11)](https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf#page=7), modulus 5 has φ = 4, cπ(5)·4 < 1 and xπ(5) ≤ 8,000,000,000. Each reduced residue class contains between B and B(1+5/(2 log x)) primes through x. Since log x > 20 and x/log x increases on this range, B > 10,000 and the upper bound is at most 9B/8. Each sign is exactly two reduced classes, so its count before filtering lies in [2B,9B/4]. This gives GroupedAP. Lean removes at most 2, 3, 7, 11, 13, 19 from each side, using an error allowance of six. The prime 5 has character zero.

For a prime beyond the sieve let j be its rank. At least j/3 earlier primes have the opposite sign. Let q be the last of those. Its rank i is at least 100 because the tail estimate gives j ≥ 300. At rank i at most 2i/3 primes have that sign, by the finite or the analytic input as appropriate. All the opposite primes are already present there, hence j ≤ 2i. This proves the rank condition everywhere.

## Reproduction and scope

Compile Ranks49.cpp with C++17 and optimization. Build VerifyRanks49.cpp with C++17 and -lprimesieve (tested with 12.15). Run both without arguments. In the existing Lean 4.35.0 project build IsolatedCriterion49 and Rank49, then Balance49, Progression49 and Total49, using leanchecker on each module. Refs49.lean extracts direct references. Total49.uniformCost and Total49.below keep the finite and analytic inputs explicit.

The nine counts in evidence49.json are descriptive checks. They include the already known 30-prime witness cutoff. A small isolated population alone says nothing sufficient about the other unmatched vertices. Multiple nonisolated vertices may compete for the same neighbor.
