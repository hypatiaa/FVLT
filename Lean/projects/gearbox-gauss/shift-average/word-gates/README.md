# Fourier word gates

For L ≥ 2, M = L² and r ≥ 1, square_word_gates identifies the retained and fully restored circuits and proves unitarity of the retained matrix. The input starts with the most significant word. The output reverses word order.

GearboxPeak proves the exact maximum of the omitted **unwrapped** turns. The proof sums the caps by diagonal, then takes both indices equal to Mʳ − 1. B_closed gives the closed form and B_lt proves B < (r − 1)/L for r ≥ 2. A raw phase estimate alone does not give the matrix operator norm.

The historical draft comments in WordGates and WordBounds predate verification. The sources here preserve the checked bytes. See replay252.log, replayPeak.log, audit.log and GearboxPeak.log. Audit.lean inspects fourteen theorems. Run bash replay.sh with the parent Mathlib environment and Lean 4.35.0.

## Full theorem

[gearboxTarget](GearboxOperator.lean) proves every conjunct of [Target](GearboxWordBounds.lean). It combines the circuit identities and unitarity with the sharp raw-turn maximum, the digit witness, the strict bound for r ≥ 2, the per-layer hybrid estimate and the final Euclidean operator bound min(2, 2πB). See the [axiom report](GearboxOperator.log) and [kernel replay](replayOperator.log).

## Exact two-word error

[The second theorem](GearboxChord.lean) sharpens the estimate for exactly two words. It proves an upper bound for every input and exhibits a unit vector attaining that same chord length 2 sin(π B(M,L,2)). See the [axiom report](GearboxChord.log) and [kernel replay](replayChord.log).
