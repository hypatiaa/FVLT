# Three Fourier and phase steps on a finite wheel

For every n ≥ 2, let F be the unnormalized positive Fourier matrix, D the diagonal quadratic phase, and G the sum of its diagonal entries. Lean proves (FD)³ = (nG)I. G1 squares the phase to obtain the Fourier root. G2 proves the quadratic phase is periodic in the tooth index. G3 completes the square and uses Fourier orthogonality. [Lean declarations](GearboxGauss.lean#L32) · [Atlas walk](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/#gearbox)

Membrane compiled the pinned source with warnings treated as errors and kernel-replayed it on Lean 4.35.0. Each conclusion uses only the three standard axioms. With the toolchain installed and LEAN_PACKAGES pointing at the pinned Lake packages directory, run python replay.py. [Replay output](MEMBRANE_REPLAY.log) · [Replay script](replay.py)

## The 720-tooth wheel

A separate exact cyclotomic calculation gives G(720) = 6(1+i)√10. For U = (F/√720)D this gives U³ = exp(πi/4)I and U¹² = −I. The 720 scalar evaluation is an exact computation outside the G1–G3 Lean replay. The walk establishes the finite matrix relation. Its proposed attachment to a global theta lift still requires an intertwining map. [Exact scalar check](check_720.py)

## Checked 720-tooth specialization

Nucleus replay verifies the exact Gauss sum and the normalized 720-tooth operator’s twelfth power. The scalar agrees with the arithmetic sign in FVLT Proposition 8.39. The physical double-cover identification remains open. [Lean package and Nucleus replay](at-720/README.md)

## Word phases and shift averaging

For every square radix M = L² with L ≥ 2 and every positive word count, Lean counts the omitted whole turns and proves the two-shift average in Lemma IV.2 of *Optimal Approximate Quantum Fourier Transform*. The result is a finite matrix identity. Gate implementation and complexity remain separate questions. [Word decomposition and replay](shift-average/README.md) · [Proof walk](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/#gearbox-turns)
