# Transport through the divisor lattice

Lean 4.35.0 checks the layer implications. The Gram comparison uses Lean 4.36.0 separately. Logs list selected axiom checks. Uniform capacity and independent cancellation remain open.

## Block certificates for layer 5

Control supply at the opening and demand at the closing of a block. A uniform estimate is still required.

- [Count separated demand jumps](Jumps.lean) — No single opening can cover two jumps whose later demand exceeds the supply at the first. This gives a lower bound on the number of openings.
- [Open only when the previous supply runs out](Jumps.lean) — If every greedy opening can pay its bill and supply is monotone, the greedy cover uses as few openings as possible.
- [Divide each doubling interval into 32 blocks](Jumps.lean) — Every row from 32 onward belongs to one block indexed by an integer from 32 through 63 and a power of two.
- [Compare endpoints to pay the interior](Jumps.lean) — For monotone supply and demand with zero early demand, sufficient opening supply for the last bill implies coverage throughout each block.
- [Transfer the block tests to layer 4](Jumps.lean) — If every residue and block comparison holds at this cutoff, layer 4 covers layer 5. Checking all cutoffs remains open.

## Half-turn routes and signed interference

The bound assumes one gcd weight per label with absolute value between one and two. It does not imply row capacity.

- [Lift an opposite pair to a Gram matrix](../route-clock/gram/Gram900.lean) — The outer product of the vector (a, −b) with itself is positive semidefinite for any real weights.
- [Diagonal energy leaves the sign undetermined](../route-clock/gram/Gram900.lean) — Two time weightings have equal pointwise squares and opposite totals on the six pairs at 900.
- [Which gcd labels change at a half-turn?](../route-clock/gram/Atlas.lean) — For N = 2m and u = gcd(t,m), both labels are u when 2u divides m. Otherwise they are u and 2u in some order.
- [One weighting attains every upper bound](../route-clock/gram/Atlas.lean) — A single admissible gcd weighting attains the maximum cross total, eight times the number of changes minus twice the number of stays.
- [Add the Gram matrices](../route-clock/gram/Interaction.lean) — The sum remains positive semidefinite for a supplied list of pair times.
- [When all bounded weights offset the diagonal](../route-clock/gram/Interaction.lean) — The signed cross total is strictly negative for every allowed weighting exactly when stable pairs outnumber changing pairs by more than four to one.
- [Transport selected cross terms](../route-clock/gram/Atlas.lean) — When scaled gcd labels carry weights multiplied by a common factor, the selected total scales by its square. Additional routes require separate control.
- [Track the half-turn under a common prefix](../route-clock/gram/Interaction.lean) — Prepending the same prime word scales the clock separation by its product. The shifted gcd labels can change.

## Why half-turn counts cannot fund rows alone

The geometry and the demand populations need a separate correspondence. These steps compare the two constructions.

- [Active row indices are odd](Bridge.lean) — A nonempty layer requires the row to be coprime to six.
- [Equal labels force an even half-turn](Bridge.lean) — If t and t+m have the same gcd with 2m, then m is even.
- [No stable pair at the direct lift](Bridge.lean) — At a layer 5 demand jump with index d the direct atom 2d has zero stable pairs, regardless of time multiplicities.
- [Match both populations at one scale](Bridge.lean) — A sufficient transfer needs a bound from heavy demand to changing pairs and from stable pairs to timely supply at a common scale. These comparisons are hypotheses.
- [Offset of the apex at 12](Bridge.lean) — With one exponent two and the others one, closed regular phases and the stated cubic coordinate give squared displacement one third.
- [Offset of the apex at 720](Bridge.lean) — Under the coordinate hypotheses for depths four, two and one the real component is at least three fifths, so squared displacement is at least nine twenty-fifths.

## Paying with fewer prime directions

The matching criterion is exact for this rule. The inequalities over all cutoffs are open.

- [Read the prime labels back](Paths.lean) — Recording the prime with each displacement lets us recover the ordered route for any displacement function.
- [A prime row requires a new direction](Paths.lean) — For prime demand index at least three, any positive donor index by the two-thirds deadline is coprime to it.
- [Count unions of downward rectangles](Paths.lean) — An injective allocation respecting both coordinate bounds exists exactly when every finite union of lower rectangles contains at least as many donor slots as requests.
- [Count tickets with multiplicity](Paths.lean) — Each row contributes the specified number of copies of its squared population, filtered by residue.
- [Apply the staircase test to actual bills](Paths.lean) — If all staircase inequalities hold for this cutoff and every residue, layer 4 pays layer 5 without reuse.
- [Exchange 35 for 23](Paths.lean) — Replacing 35k by 23k preserves the residue modulo six and beats the deadline.
- [Different multipliers give different donors](Paths.lean) — The 23k indices are distinct across different k. Other exchange rules might still compete for them.
- [Check the donor stock before exchanging](Paths.lean) — If each selected donor has at least twice the corresponding heavy count, the selected bills fit in the layer 4 prefix. This hypothesis can fail.

## Congestion and prime exchanges

Distance counts prime insertions and deletions on squarefree rows. A uniform estimate on actual slot loads remains open.

- [Two edits allow arbitrarily many candidate rows](Congestion.lean) — A fixed index seven admits arbitrarily large finite sets of candidate primes. These are potential edges without a claim of actual demand or stock.
- [A finite exchange list bounds incoming rows](Congestion.lean) — Each positive denominator in a fixed substitution determines at most one multiplier for a given donor. Row multiplicity is bounded by the list size.
- [Large primes escape a fixed exchange list](Congestion.lean) — When a prime row exceeds the source factor, any positive replacement multiple misses the deadline. Actual jumps require a separate argument.
- [Round fractional coverage to whole tickets](Congestion.lean) — If nonnegative edge weights cover each request and load each slot by at most one, Hall gives a disjoint assignment.
- [Fund the actual layer with allowed edges](Congestion.lean) — Apply the fractional criterion to residue classes, deadlines, prime counts and edit radius. The existence of the weights is assumed.
- [Normalize scores over each neighborhood](Congestion.lean) — If every request sees positive total score and each slot receives at most one after normalization, layer 4 pays layer 5.

## Descent of excess load

The potential sums positive overload across all donor slots. Arithmetic descent remains open. The rational update and rounded numerical tests are distinct.

- [Bound every shortage by one potential](Potential.lean) — For nonnegative payments on allowed edges that cover every request, the shortfall of any collection against all its donors is at most the total positive slot overload.
- [Stop when total overload is below one](Potential.lean) — Every Hall shortage is an integer. If the total positive overload is less than one, no positive shortage is possible and disjoint payment exists.
- [Apply the stopping test by residue](Potential.lean) — An allowed assignment with total overload below one in each residue suffices for layer 4 to fund layer 5.
- [Keep every donor price positive](Potential.lean) — The price is the greater of one half and the slot load. It stays strictly positive even for an unused donor.
- [Price a donor by its load](Potential.lean) — If the normalization divisor for each request is at least a positive b, the exact updated load at any slot is at most 1/b.
- [Keep the peak below its previous bound](Potential.lean) — When every request pays exactly one, the rational update preserves any upper bound of at least one half on the slot loads. This does not prove strict descent.
- [Strict decrease can stay above one](Potential.lean) — For a rational parameter in (0,1], shrinking it gives another such parameter with a smaller value of the example potential, still above one.
- [A positive minimum drop suffices](Potential.lean) — A fixed positive drop whenever the potential is at least one forces some iterate below one.
- [A finite set of values also suffices](Potential.lean) — If the potential takes finitely many values, strict decrease whenever it is at least one forces a value below one.
- [Transfer descent to layer 5](Potential.lean) — For each residue, assume allowed payments covering the bills, finite range of overload and strict decrease while overload is at least one. Then the layer 5 charge is covered at this cutoff. The descent hypothesis is open.
