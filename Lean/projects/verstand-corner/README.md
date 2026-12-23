# Opposite corners on an affine grid

[Corner.lean](Corner.lean) proves that three sample offsets recover the center of every affine integer field exactly by averaging if and only if the offsets sum to zero. A curved field supplies a counterexample to unrestricted recovery. The module uses doubled integer coordinates. This is a geometric result, with no claims about model performance.

Run Lean 4.35.0 with `lean Corner.lean`. [Axiom output](Corner.log) · [Apache 2.0](../../../LICENSE)
