# What the clock remembers

18 December 2026

Start at 1. At each move, add the current divisor to the clock, then multiply the divisor by one prime. Finish at the specified atom. The question is whether elapsed time tells us the order of the moves. Only monotone prime routes and exact readings are considered.

## The 900 cube

Each of the exponents of 2, 3, and 5 can be 0, 1, or 2. The 27 rooms form a 3 × 3 × 3 cube. All 90 paths from one corner to the opposite corner end in the same room. Each takes a different time.

| Last move | Previous room | Range of final times |
|---|---:|---:|
| ×5 | 180 | 235–336 |
| ×3 | 300 | 379–556 |
| ×2 | 450 | 567–781 |

A valid time picks one band. Subtract the previous room from that time and walk backward. At every divisor of 900 the available last-move bands are disjoint. The bands give extrema. Some times between them are absent.

To check this, let S(1) = {0}. For each prime p dividing n, shift S(n/p) by n/p. Their union is S(n). The [integer check](branches.py) tracks multiplicities as well as ranges. [Results](branches.txt). One can also get the extrema by sorting the earlier primes. Swapping adjacent p,q at room x changes the time by x(p−q), leaving the subsequent rooms unchanged.

## Where 720 loses a bit

At 720 the ×3 band ends at 471 and the ×2 band begins there. The fastest prefix to 360 and slowest prefix to 240 give

- 1 + 2 + 4 + 8 + 24 + 72 + 360 = 471
- 1 + 5 + 15 + 30 + 60 + 120 + 240 = 471

One second-step reading, 3 or 6, separates them. Of 105 routes this is the only collision. Any measurement computed solely from the final time must still agree. [Cube.lean](Cube.lean) proves unique decoding at 900 and exhibits the split at 720. The counts and range checks above are separate finite computations.

## Four additional readings are optimal at 720720

The endpoint and final time are given. Save cumulative times after steps 2, 4, 6, and 8. Start at the end. For a pair of moves p,q starting at x, the final room E is xpq and the elapsed time D is x(1+p). Thus D/E = (1+p)/(pq). The 36 ordered pairs over 2, 3, 5, 7, 11, 13 have distinct ratios. Decode the pair, divide E by pq and repeat. This uses exact integer cross products.

- [RouteWitness.lean](RouteWitness.lean) proves three_insufficient. Four pairs of routes require observations in four disjoint sets of positions, {2,3}, {4,5}, {6,7}, and {8,9}.
- [Four.lean](Four.lean) proves the ratio table, the inverse step, and induction for any even length over this alphabet with known positive product.
- [Upper.lean](Upper.lean) checks length ten by sharing a subproof per divisor. The theorem four_sufficient proves injectivity for all valid routes. This determines the fixed checkpoint minimum. Adaptive schemes and minimum bit cost are separate questions.

## Verification

Run [verify-clock.ps1](verify-clock.ps1) in this directory with Lean 4.36.0 installed through elan on Windows. Alternatively set LEAN_PATH to this directory and run lean -DwarningAsError=true -o NAME.olean NAME.lean then leanchecker NAME for RouteWitness, Four, Upper, and Cube, in that order. [Source hashes, axioms and kernel replay](clock-replay.txt).
