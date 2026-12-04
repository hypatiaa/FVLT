# Virasoro action and the FVLT conductor readout

Membrane compiled all six modules from source with warnings as errors and replayed them with Lean’s kernel. The audit covered 46 theorem declarations and used only the standard Lean axioms. [Replay receipt](REPLAY.txt)

The corrected construction forms an output in the ambient polynomial Fock space, reduces its frequency labels modulo 720, and reads the degree-one coefficients at exact conductor 720. The resulting polynomial on encoded shell signals agrees with the existing FVLT Fourier projector. Its squared coefficient norm, multiplied by 720, gives the existing sum-scale energy. The complementary degree-one coefficients satisfy a separate exact sum-of-squares identity. Periodization adds amplitudes that have the same residue. [ConductorReadout.lean](ConductorReadout.lean)

## What the projection does to the bracket

For an idempotent \(P\) and ambient operators \(A,B\), Lean proves

\[
[PAP,PBP]=P[A,B]P-PA(1-P)BP+PB(1-P)AP.
\]

The first term takes the bracket before measuring. The other terms account for a move out of the measured sector followed by a return. Lean proves that the compressed bracket equals the measured ambient bracket exactly when those ordered contributions agree. Applying the formula to an ambient Virasoro bracket sends the central identity to \(P\) and gives the two complementary terms explicitly. [Compression and Virasoro formulas](ConductorReadout.lean)

## The oscillator calculation

On polynomial states, creation at positive label \(j\) is multiplication by \(w_j\), annihilation is \(j\partial_j\), and the vacuum is \(1\). Lean evaluates the constant coefficient of the commutator of the positive and negative normal-ordered modes. For every index \(m\) and for every cutoff on the mixed terms, the ambient answer is

\[
\frac12\sum_{1\le j<m}j(m-j)=\frac{m^3-m}{12}.
\]

If both oscillator labels in each pair must be coprime to \(N\), the value at \(m=2\) is \(1/2\), while the value at every odd \(m\) is zero for even \(N\). The values at \(m=2\) and \(3\) force incompatible central charges. At \(N=720\), the filtered value at \(m=8\) is \(7\) against the ambient value \(42\), giving a second incompatibility that uses only even total indices. [Polynomial operators](VacuumOperators.lean) · [Vacuum identity and obstruction](VirasoroVacuumBridge.lean) · [Exact scalars](VacuumCharge.lean)

On the bin-7 state, the first modes take the state to \(7w_6\) and \(7w_8\), which the conductor readout sends to zero. The two ordered compositions return \(56w_7\) and \(42w_7\). Taking their difference first leaves \(14w_7\) in the conductor. [Bin-7 example](ReadoutExamples.lean)

The operator calculation proves the vacuum readout for all modes and the specified first-mode transitions on polynomial states. The full all-state brackets for the infinite normal-ordered sum and its Hilbert-space implementation remain separate proof targets. The compression identity applies to any supplied ambient representation.

## Replay

Use Lean 4.35.0 with the existing Mathlib package cache at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Run `python replay.py --packages <Lake package directory>` to recompile and replay. The package includes the pinned FVLT `FockCheck.lean` dependency. [Axiom audit](Audit.lean) · [Replay receipt](REPLAY.txt)
