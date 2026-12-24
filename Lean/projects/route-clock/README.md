# What the clock remembers

[Gram matrices and half-turn interference](gram/README.md)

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
- [Upper.lean](Upper.lean) checks length ten by sharing a subproof per divisor. The theorem four_sufficient proves injectivity for all valid routes. This determines the fixed checkpoint minimum. Minimum bit cost is a separate question.

If earlier readings remain available and we choose positions after seeing the final time, [three queries are optimal](adaptive/README.md). The five-route lower bound has a kernel proof. The exhaustive upper check additionally trusts the Lean compiler.

## When two four-step routes have the same time

Start with the two orders (a,b,c,d) and (c,b,d,a). Both reach abcd. Their times are 1+a+ab+abc and 1+c+bc+bcd. Collecting terms gives the equivalence

$$
T(a,b,c,d)=T(c,b,d,a)
\quad\Longleftrightarrow\quad
(a-c)(b+1)=bc(d-a).
$$

[FourPrime.lean](FourPrime.lean) proves both directions for all natural entries. The differences are signed integers. Natural subtraction would silently turn both negative differences into zero for (3,7,5,2), although the two clocks read 130 and 111. The theorem truncated_counterexample checks this pitfall. To infer a collision of prime routes, four_prime_collision additionally requires prime entries and distinct orders.

Choose a = c+mb, b+1 = nc and d = a+mn with m positive. The left side becomes mbnc and the right side becomes bcmn. The theorem parameter_family certifies the collision whenever the four factors are prime.

| m | n | First order | Second order | Product | Time |
|---:|---:|---|---|---:|---:|
| 1 | 2 | 5,3,2,7 | 2,3,7,5 | 210 | 51 |
| 3 | 2 | 11,3,2,17 | 2,3,17,11 | 1122 | 111 |
| 2 | 2 | 13,5,3,17 | 3,5,17,13 | 3315 | 274 |

This family concerns one permutation pattern. It leaves open the full classification, minimality of a general family member, and infinitude of simultaneous prime choices.

## How collisions propagate

[Inheritance.lean](Inheritance.lean) allows all primes. Appending identical steps to a colliding pair preserves its time equality and the difference in order. Every positive multiple therefore inherits a collision. Uniqueness descends to all divisors.

At any room x on a route, elapsed time so far is strictly less than x. The remaining steps add x times their clock from 1. Dividing the final time by x recovers both pieces as remainder and quotient. Two colliding routes at a divisibility-minimal obstruction can therefore share no intermediate room. Otherwise one of the two pieces would already collide at a proper divisor.

[Forward enumeration](census.py) and [output](census.txt) record 17 divisibility-minimal obstructions through 2000. Extending to 3003 finds 2380, 2808, and 3003. The first odd case is 3003. Lean checks its collision at 316, the 17 initial witnesses, and the odd family example 3315. The counts, completeness of the search, and minimality checks come from the finite enumeration.


## Verification

Run [verify-clock.ps1](verify-clock.ps1) in this directory with Lean 4.36.0 installed through elan on Windows. Alternatively set LEAN_PATH to this directory and run lean -DwarningAsError=true -o NAME.olean NAME.lean then leanchecker NAME for RouteWitness, Four, Upper, Cube, Inheritance, and FourPrime, in that order. Run python -B census.py separately to reproduce the finite search. [Source hashes, axioms and kernel replay](clock-replay.txt).

## Arithmetic modifications on 900

[RoutePhase](RoutePhase.lean) · [Target replay](RoutePhase.receipt.json) · [RouteWeights](RouteWeights.lean) · [Target replay](RouteWeights.receipt.json)

The room d represents multiples of d. After multiplication by p the new multiples form a subset, and the old coefficients agree in that quotient exactly when they agree modulo p. Changing the order of two prime steps preserves the room. A phase defined by differences of endpoint potentials telescopes. Our departure clock instead gives a gap of d(q−p) on a square.

All 36 elementary squares on 900 have gaps below half a turn. Among the 90 complete routes, six disjoint pairs differ by 450 ticks. For a unit complex number z with z^450 = −1, these twelve terms cancel in the equal-weight sum, giving a magnitude bound of 78. For general weights each pair leaves the signed difference times its earlier phase. Weights depending only on time modulo a divisor of 450 give exact pair cancellation.

These are finite clock results. Uniform cancellation for the arithmetic chains remains open. Compile in a Lean 4.36.0 Mathlib environment at the commit in the receipts, with RouteWitness, Four and Cube built first, then RoutePhase and RouteWeights. The existing plain Lean clock check remains separate. The receipts cover the two new targets only. The strict replay driver declined an imported clock compiler helper marked partial during a separate dependency check. Old sources compiled, and their prior checks are recorded above.

## Which phase pairs survive growth?

[Regeneration](Regeneration.lean) · [Target replay](Regeneration.receipt.json) · [RouteValuation](RouteValuation.lean) · [Target replay](RouteValuation.receipt.json)

Build these in that order after RouteWeights. A common prime prefix multiplies the old half-turn separation and the atom size by the same factor. Two disjoint pairs on 60 therefore lift to each prime-word prefix. Starting the prefix with 5,2,2 makes both clock values divisible by four and bounds the absolute difference of their signed arithmetic weights by 1/2. This is an absolute amplitude bound, with no guarantee of opposite signs or a uniform relative saving.

For divisibility, logarithmic size satisfies the meet/join valuation law. Any monotone valuation with a top element admits only zero rank in the all-real additive shift law. This distinguishes the bounded divisor model from a nonzero-rank shifted lattice.

## The real shift and the six coordinates

[Shift900](Shift900.lean) constructs the two separate interfaces from [RealValuedLattice](RealValuedLattice.lean). The bounded model uses three exponents from 0 to 2. Lean checks labels against divisibility through 900, the logarithmic valuation law, strict increase, bottom value zero, and both sequence-limit obligations. This supplies a CompleteRankLattice.

For any ShiftLattice of nonzero rank the orbit of every point under real shifts is injective. Equality of the images forces equality of the shifts by comparing valuations. Consequently even a countable union of finite atoms cannot itself supply such a carrier. The extension uses the product order on rooms and a real coordinate. The valuation at (d,t) is log d + t and shifting by s adds s to t. The rank is one and at t = 0 the original valuation is recovered. This is an added real degree of freedom.

[Mask900](Mask900.lean) checks the same six prime-power tests as the diagonal [Frobenius mask](frobenius/Frobenius900.lean). They distinguish every room, take meet to intersection and join to union, and give the logarithmic gain along comparable rooms by summing log p for each changed bit. These results concern the lattice interfaces and mask coordinates only. Construction of a full arithmetic Gaussian geometry with compatible reduction remains open.

### Reproduction and attribution

Compile RealValuedLattice, Shift900 and Mask900 in order in the same Lean search path using Lean 4.36.0 and the Mathlib commit in the [shift](Shift900.receipt.json) and [mask](Mask900.receipt.json) replay records. Respectively 38 and 17 target constants passed kernel replay. Dependencies were compiled or imported, without a full dependency replay.

RealValuedLattice.lean is unchanged from the Alpöge–Anonymous–Claude readable edition at revision 91ea0fd9, project 13-abc-number-fields, src/P/Framework/SubmoduleSystems/MeasuredSystems/RealValuedLattice.lean, identifier P.M01175. Its SHA-256 is 761b4263f84be72a9949ebaecdd027874d7ed6a924045ae9d09276914a208115. It was compiled as a standalone dependency here. The original project targets 4.34.1. See its [Apache 2.0 license](RealValuedLattice.LICENSE) and [notice](RealValuedLattice.NOTICE).
