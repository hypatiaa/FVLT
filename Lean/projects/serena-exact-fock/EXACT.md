# A particle before complex evaluation

Robin Miller and Discipline · 14 December 2026

[ExactFock.lean](ExactFock.lean) · [Evaluate.lean](Evaluate.lean) · [Nucleus log](NUCLEUS_REPLAY.txt) · [Exact packet audit](ExactFock.audit.json)

## The result

The two-mode polynomial Fock construction, its creation and annihilation rules, its one-particle state, and its exact Vernier turn work without Classical.choice in this Lean build. The translation into the existing complex normalized state uses Classical.choice. The dependency belongs to these definitions and proofs. No necessity theorem about complex analysis or quantum mechanics follows.

## How to read the coefficients

At a fixed site write f(m,n,j) for the integer coefficient of the monomial x^m y^n carrying phase tag j on a wheel of q teeth. The occupation indices m and n count particles in the two modes. The phase index is a label on a coefficient, never an extra particle. Bounded D says that entries above total degree D vanish. Since the wheel is finite, these bounded arrays are polynomials. The operators are also defined coefficientwise on unrestricted arrays. No norm or convergence is asserted for those arrays.

Multiplication by x creates a particle in the first mode. Differentiation in x annihilates one and pays the multiplicity m. Swapping x and y gives the second pair of operators. The Lean theorems ccr and ccr_right say that annihilating after creation gives the original state plus the result of creating after annihilation. The theorem mixed proves that annihilation on the left commutes with creation on the right. The theorem count proves that the number operator multiplies each coefficient by m+n.

Start with vacuum terms carrying tags 0 and r. Create one left excitation from the first and one right excitation from the second, then **add the two alternatives**. Both terms have total degree one. The theorem present exhibits a coefficient equal to one, and walker_count proves that the number operator returns the whole state unchanged. This gives a nonzero one-particle eigenvector.

The tag r is the exact remainder of elapsed ticks times tooth modulo wheel size. The theorem recover_turn reads the unique high-mode tag back as the walker's reduced rational turn. For the two routes through 240 and 360 the tags are 10 and 25 on wheel 35 at tooth 1. At tooth 7 both are zero. Lean proves the complete exact states differ in the first test and coincide in the second.

## Where classical dependencies enter

Evaluate.root sends j to the complex beat for j/q turns. Evaluate.evalRow sums each row's signed coefficients against those roots. Evaluate.embed reads the two degree-one rows at the supplied site and multiplies both by the earlier walker's common normalization amplitude. These declarations live in Serena.ExactFock in [Evaluate.lean](Evaluate.lean).

The theorem agrees identifies the evaluated state with the earlier complex walker for any walk whose endpoint matches the supplied site in Div(10800). The theorem actual_square in [Realize.lean](Realize.lean) connects that endpoint construction to the two explicit sequences of hops at wheel 35.

The formal tags distinguish more than complex evaluation in general. For example, on an even wheel the sum of the tags at zero and half a turn evaluates to zero. This work does not claim that evaluation is injective, that it intertwines arbitrary higher-degree dynamics, or that the full completed Hilbert space has been constructed without choice.

The replay uses the same frozen Serena tokenizer for Route, ArithmeticWalk, and ExactFock. The decoded declarations are matched to the compiled modules, and the kernel rechecks the theorem bodies. The full complex evaluation and the earlier walker are checked separately with leanchecker.
