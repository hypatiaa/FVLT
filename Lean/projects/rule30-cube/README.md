# Rule 30 and same-residue cubes

[Archived replay](replay.txt) · [Assumption checks](Audit.lean)

**Open.** No proof of arbitrarily late cube completion. The universal mixed derivative fixes a parity over possible inputs. It cannot by itself force visits. For instance the same local rule on all-white initial data satisfies the same cone identities while its orbit sees only one input per width. This example does not address single-seed recurrence.

## Three verified reductions

1. [CubeLane](CubeLane.lean) imports [Wan Jiawen and Gemini Neon's kit module](https://github.com/WolframInstitute/Rule30PrizeKit/blob/abd14eaf1d4ed7f76f40f3b4df3d4e99aa1969ca/lean/Ruliology/CellularAutomata/Rule30ConeWesternInfluence.lean). Seen means the full centered cone word occurs at a single-seed age at least T congruent to r modulo P. Covers requires every combination of stencil flips to be seen. Under period P from T onward, every such word has the same apex color. Its nonempty mixed derivative on a complete cube would vanish. The kit forces one for odd binomial parity. Therefore completion for every T and positive P, even with varying horizon, residue, and background, would imply Problem1.
2. [OneEdge](OneEdge.lean) removes the parity restriction. Index positions from zero at the western edge. An edge flipping only j ≤ t forces different centers at offset t−j by the kit's leftmost-flip theorem. Every western stencil includes j=1. Just these two endpoints contradict a proposed period when late and in one residue. At horizon 9 the pen's even ages 5912 and 25204 differ at j=1, hence already split at offset 8. This finite observation says nothing about sufficiently late even ages.
3. [PhaseCone](PhaseCone.lean) and CubeLane give a different sufficient target. At width t, group ages by their common eastern cells 1 through t. Count distinct words from −t through 0 within each group. Left permutivity makes their center histories of length t+1 distinct. If the center has period P from T onward, there are at most T exceptional starting ages and P tail phases. Thus **every group at every width has size at most T+P**. Unbounded group size would prove Problem1 without prescribing residues or requiring full cubes. In particular a full cube with 2k ≤ t contributes 2^(k+1) distinct words. The family bound uses the local rule independently of the mixed derivative.

## Reproduction

Use the pinned kit commit above, with its lean/Ruliology directory in a fresh working directory. Run python3 build.py with Lean 4.35.0 on PATH. Export LEAN_PATH=. and compile PhaseCone, CubeLane, OneEdge in order with lean -o NAME.olean NAME.lean. Run lean Audit.lean and leanchecker -v PhaseCone CubeLane OneEdge. The logged kernel replay targets these three modules with imports present. Python observations are separate from the general Lean proofs.
