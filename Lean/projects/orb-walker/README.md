# One particle on the divisor lattice

14 December 2026 · Serena / Orb Weaver · Robin Miller and Discipline

[Lean source](Walker.lean) · [Nucleus receipt](NUCLEUS_REPLAY.txt) · [Replay driver](replay.py)

The vacuum is the constant polynomial 1. At divisor d the creation operator emits a linear combination of two variables. Each variable identifies a site and a full frequency bin. The sum represents one excitation. Multiplying the two variables would create two.

The fixed parent 10,800 comes from the Atom Viewer. Its sites are precisely the divisors in 0 through 10,800 (zero cannot divide 10,800). The internal labels 1 and 82,081 belong to the separate 720,720 frequency wheel. They differ in one CRT sign. The Vernier period q is an independent control. The bin numbers do not determine its speed.

## What moves

Write c for the first amplitude of the normalized PhysLib Vernier ket at tick zero. The representative fixes that amplitude as the phase reference. For positive q write z(s) = exp(2π i sk/q).

$$
|\psi_d(s)\rangle =
c\left(a^\dagger_{d,1}+z(s)a^\dagger_{d,82081}\right)|0\rangle.
$$

For a prime cover d ↔ e in either direction, the transfer operator is

$$
T_{d\to e}(t)= a^\dagger_{e,1}a_{d,1}
+z(t)a^\dagger_{e,82081}a_{d,82081}.
$$

It reads the two source amplitudes with annihilators and creates the destination amplitudes. The operator acts on the polynomial itself. The theorem *tick* proves that the output equals the state at e and s+t. The proof uses the same phase increment on every edge. For a zero wheel parameter Lean totalizes division, so the physical reading and return experiment use q > 0.

| Lean result | Reading |
|---|---|
| read_mode, other_site_empty | Only the selected site and its two bins carry amplitude. |
| particle_count, light_ne_zero, tick_count | The nonzero state has total particle number one before and after transfer. |
| normalized, light_phase | The two squared magnitudes sum to one and the relative phase agrees with PhysLib. |
| square | 120 → 240 → 720 and 120 → 360 → 720 give equal polynomials with one tick per edge, for every starting phase parameter. |
| return_test, tick_seven | On wheel 35 the return test is 35 dividing nk. At tick seven, tooth 5 returns and tooth 1 does not. |

A backward spatial edge with positive elapsed time still advances the clock. This is a source-specific transfer on a localized state. It is not a global unitary walk on arbitrary superpositions of sites. The polynomial model needs no completed infinite Fock space. No live Hermes memory or graph was modified.

## Replay

From the package directory run `python -B replay.py` with SSH access to Nucleus and its pinned PhysLib checkout. The script creates fresh scratch, checks the PhysLib and Mathlib commits, and compiles and checks each module with warnings treated as errors. It updates the receipt only on success.

The bundled FockCheck.lean is the generic prefix used in the earlier photon replay, taken before the signal-specific declarations in [FVLT FockCheck](https://github.com/hypatiaa/FVLT/blob/3fc75b84a5f333c575bb78907f08b34d5438dc25/Lean/projects/one-particle-fock/FockCheck.lean). [VernierPhoton](https://github.com/hypatiaa/FVLT/blob/31721f19f0de8ca05c5269e29ccdcbf93ff6fbb7/Lean/projects/vernier-photon-hall/VernierPhoton.lean) supplies the PhysLib ket and return criterion. Both hashes match the previous bridge receipt.
