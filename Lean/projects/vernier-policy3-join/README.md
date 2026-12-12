# Reverse-greedy proposal legality

The deterministic reverse-greedy sweep proposes edges between positive supply shells and negative demand shells from the actual coprime-six Möbius band. [ProposalLegal.lean](ProposalLegal.lean) checks every proposal at every cutoff.

- `shells_eq_policy3_pairs` identifies the sweep’s aligned shell list with the Hall graph’s shell list.
- `proposal_legal` proves that an edge in `proposals X` satisfies `Policy3BandHall.policy3 X`. Its two endpoints have the required signs and compatible ranks. The integer cell calculation bounds the distance between their geometric centers by \(1.151\sqrt X\), which implies the exact natural-number predicate used by the Hall graph.
- `proposal_in_positiveNeighbors` gives the corresponding indexed vertices and membership in the existing Hall neighbor set.

The proof handles zero cutoff by showing its proposal list is empty. For positive cutoffs it respects both fixed-point truncations, the dyadic cell width and the integer square root used for each center. The rank proof uses the actual Möbius signs to recover the full primitive ranks from their half ranks.

Run `python -B replay.py` with the pinned PhysLib checkout on Nucleus. The driver fetches the predecessor Lean sources at a fixed GitHub commit and builds the chain and this module together, with Lean 4.36.0, warnings as errors, trust level zero, and `leanchecker`. [Nucleus replay and axiom audit](NUCLEUS_REPLAY.txt)

The next interface is count refinement of the deterministic reservations against the native C++ bucket sweep. The independent uniform square-root estimate remains open. No RH or GRH assumption is used.
