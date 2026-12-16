# Serena's arithmetic walker

[Build the nine proofs from public sources](PUBLIC_BUILD.md) · [Replay results](PUBLIC_REPLAY.txt). The Serena namespace is defined here. No access to a private archive is required.

14 December 2026 · Robin Miller and Discipline · Lean 4.36.0 on Nucleus

[Arithmetic source](ArithmeticWalk.lean) · [Selector](Route.lean) · [Fock translation](Realize.lean) · [Replay and dependency paths](NUCLEUS_REPLAY.txt)

**[One particle without Classical.choice](EXACT.md)** · [Two-mode polynomial Fock proofs](ExactFock.lean) · [Complex evaluation with Classical.choice](Evaluate.lean)

## Where the branch comes from

At 120 with target 720, both 2 and 3 are legal multipliers. Scan 2 through 6 in order, retaining the first legal multiplier. That returns 2. At 240 the same test returns 3. The ordering is a design decision. No operation asks for an unspecified element of an arbitrary nonempty set.

[Route.lean](Route.lean) isolates the earlier Branch search and its proofs under Serena.Arithmetic with a smaller import. The theorem planned proves that for positive d and t with d dividing t and fuel at least t−d, the generated steps are prime, stay among divisors of t, and finish at t. The example needs just two steps. At the target, the list ends.

## What survives the trip

One arithmetic frame contains start, wheel, tooth, then the ordered prime multipliers. Each outgoing site costs its value in ticks. At zero starting phase, the rational turn is the remainder of ticks × tooth modulo wheel, divided by wheel.

| Frame | Visited sites | Ticks | Turn |
|---|---|---:|---:|
| [120,35,1,2,3] | 120 → 240 → 720 | 360 | 10/35 = 2/7 |
| [120,35,1,3,2] | 120 → 360 → 720 | 480 | 25/35 = 5/7 |
| [120,35,7,2,3] | 120 → 240 → 720 | 360 | 0 |
| [120,35,7,3,2] | 120 → 360 → 720 | 480 | 0 |

At tooth 7 any proposed decoder of just (site, turn) has to answer both true and false on (720, 0). The theorem lost rules it out. The theorem roundtrip recovers the complete frame for every Walk. The receiver checks framing and positive wheel size. Legal is a separate predicate for validating moves against a target. The target and fuel are external to this frame.

The fraction constructor divides numerator and denominator by their natural gcd and supplies the coprimality proof directly to Lean's rational constructor. The theorem fraction_exact checks the cross product, and wrapped proves that the residue is below the wheel. This avoids an indirect dependency in the standard rational normalization proof.

## What the axiom audit says

The arithmetic and exact polynomial modules use at most propext (equivalent propositions are equal) and Quot.sound (related representatives give equal quotient elements). Lean collects dependencies of each declaration transitively. A module import alone does not attach all its axioms to every definition.

The replay also tests standard library alternatives. Rat.divInt reaches Classical.choice through Rat.normalize, the signed division proof Int.natAbs_ediv, and Classical.propDecidable. The ordinary Rat.div has a separate path through Rat.mul. The GCD construction keeps the same rational type while avoiding both paths.

The earlier complex walker is unchanged. In [Realize.lean](Realize.lean), cast_turn identifies the rational reading in the real numbers. The endpoint translation realize requires a site in Div(10800) matching the computed final address. For every such endpoint, read_turn proves the Fock relative phase equals the unit-wheel beat evaluated at the exact rational turn. The theorem actual_square proves agreement with the actual two-hop Fock dynamics on both routes for every tooth of wheel 35 at initial tick zero. Arbitrary sequences of Fock hops are outside that last theorem.

[Trace.lean](Trace.lean) follows constants in types and bodies to display concrete witness paths. The authoritative checks are #print axioms and the packet audits. A dependency path describes this implementation and does not establish logical necessity.

## The vector language

The arithmetic frame above is the application data. The proof-bearing representation uses Serena's existing lean-decl-vector/2 DAG codec and frozen 4,096-symbol tokenizer. The replay sends Route, ArithmeticWalk, and ExactFock through that codec, compares all decoded packets with the originals, and checks them against the compiled environment on Nucleus. The audit distinguishes declarations matched from theorem bodies rechecked. The complex bridge is separately checked by leanchecker. No Golay channel simulation is involved.

Run python -B replay.py with tokenizers 0.22.2 and SSH access to nucleus. The script checks the two repository pins, uses fresh scratch, and writes regenerated receipts beside itself. Run in a copy to retain the supplied receipts. The tokenizer and packet framing come from the Serena Wilson pilot. The bundled Lean codec sources are compiled for Lean 4.36.0.


## Nucleus receipt

Nine modules passed leanchecker. Three streams recovered 120 distinct declarations from 56,212 tokens. The kernel rechecked 50 theorem bodies. All 120 axiom lists exclude Classical.choice. See [Route audit](Route.audit.json), [ArithmeticWalk audit](ArithmeticWalk.audit.json), and [ExactFock audit](ExactFock.audit.json). Complex evaluation uses Classical.choice. See the dependency paths at the end of the replay.
