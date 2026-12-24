# FVLT tool 44 · Comparator

Source companion to [JEPA](../phase-jepa/). [Proofs and receipts](../../../Lean/projects/signed-split/). The existing stable ZIP is unchanged.

Run on a trusted compute server with Lean 4.35.0 installed through elan. Use comparator.run(operation='list') to see the permitted tactic subset. Freeze a challenge with comparator.run(operation='freeze', challenge='rowSplit'), save its digest, then use comparator.run(operation='check', challenge='rowSplit', digest=digest, proof='grind'). Use the returned status and axioms. Receipts are stored under ~/.fvlt-comparator. Timing is procedural and the ledger is local. This is not a sandbox or an independent kernel replay.

The files in targets are incomplete trusted statement prefixes, deliberately ending with := by. Keep them outside Lean build targets. Only the separately published proofs are complete. The general knotB0 target remains open.

[Definition fidelity before freezing](../definition-fidelity/) adds a separate checked protocol for JEPA and Comparator.
