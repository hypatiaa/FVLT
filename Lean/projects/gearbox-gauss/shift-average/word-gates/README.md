# Fourier word gates

For L ≥ 2, M = L² and r ≥ 1, square_word_gates identifies the retained and fully restored circuits and proves unitarity of the retained matrix. The input starts with the most significant word. The output reverses word order.

GearboxPeak proves the exact maximum of the omitted **unwrapped** turns. The proof sums the caps by diagonal, then takes both indices equal to Mʳ − 1. B_closed gives the closed form and B_lt proves B < (r − 1)/L for r ≥ 2. A raw phase estimate alone does not give the matrix operator norm.

The historical draft comments in WordGates and WordBounds predate verification. The sources here preserve the checked bytes. See replay252.log, replayPeak.log, audit.log and GearboxPeak.log. Audit.lean inspects fourteen theorems. Run bash replay.sh with the parent Mathlib environment and Lean 4.35.0.

## Full theorem

[gearboxTarget](GearboxOperator.lean) proves every conjunct of [Target](GearboxWordBounds.lean). It combines the circuit identities and unitarity with the sharp raw-turn maximum, the digit witness, the strict bound for r ≥ 2, the per-layer hybrid estimate and the final Euclidean operator bound min(2, 2πB). See the [axiom report](GearboxOperator.log) and [kernel replay](replayOperator.log).

## Exact two-word error

[The second theorem](GearboxChord.lean) sharpens the estimate for exactly two words. It proves an upper bound for every input and exhibits a unit vector attaining that same chord length 2 sin(π B(M,L,2)). See the [axiom report](GearboxChord.log) and [kernel replay](replayChord.log).

## Three or more words

[The sphere bound](GearboxSphere.lean) adds angles between successive equal-length outputs before taking the chord. For every positive word count the error is at most 2 sin(π min(B,1/2)) times the input length.

[The strict inequality](GearboxStrict.lean) holds on every nonzero input for r ≥ 3 and B ≤ 1/2. Equality would exclude zero in a middle digit before its Fourier transform and require concentration at the maximum digit afterwards. Inverting that single frequency requires every digit on a nonzero slice. The theorem threeNine uses L=3 and r=3. The exact longer-word norm remains open here.

See the [compilation, selective replay and axiom report](longer.log). GearboxSHA256SUMS refers to the flat build with all source modules in one directory. The local replay script uses the repository layout. The earlier audit.log refers to the original shorter audit.
