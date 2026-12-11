# One-photon FVLT Vernier

Robin Miller’s Vernier is represented as a PhysLib `Ket Qubit`. Basis labels \(0,1\) stand for the two frequency occupations \(\lvert1,0\rangle,\lvert0,1\rangle\). The occupation of each basis state sums to one. The two amplitudes each have squared norm \(1/2\), which supplies the normalization required by `Ket`. [PhysLib’s ket type](https://github.com/leanprover-community/physlib/blob/9dca6d9983e26ee5c4f7d78fb76cc866ce4b37f0/QuantumInfo/States/Pure/Braket.lean#L40)

For carrier \(t_1\), wheel \(q>0\), tooth \(k\), and parameter \(s\), the amplitudes are

\[
\psi_\pm(s)=\frac{1}{\sqrt2}
   e^{\pi i s(t_1\pm k/q)}.
\]

The relative phase \(\psi_+(s)/\psi_-(s)\) is \(e^{2\pi i s k/q}\). An integer step of size \(n\) multiplies it by \(e^{2\pi i n k/q}\), independent of \(s\) and \(t_1\). Lean uses `Complex.exp_eq_one_iff` to prove that the multiplier is one exactly when \(q\mid nk\).

| \(q\) | Tooth \(k\) | Return criterion | First positive return |
|---:|---:|---|---:|
| 35 | 1 | \(35\mid n\) | 35 |
| 35 | 5 | \(35\mid5n\), equivalently \(7\mid n\) | 7 |

The two first-return declarations use `IsLeast`, so they prove minimality as well as the return.

## Replay

Run `python -B replay.py` from this directory on Neo. The driver sends the Lean source to a fresh scratch directory on Nucleus and builds it against the pinned checkout at `/home/saphir/physlib`. It uses Lean 4.36.0, `--trust=0`, warnings as errors, and `leanchecker`. The checkout remains clean.

- [Lean source](VernierPhoton.lean)
- [Nucleus replay and axiom audit](NUCLEUS_REPLAY.txt)

## Phase-aware Hall matching

Run `python -B replay.py --hall` for both modules and `python -B check_hall_edge.py` to reconstruct the signed policy-3 edge from the integers. The phase comparison starts both endpoints at tick zero. The weighted decomposition applies to any injection between opposite-sign endpoints. The independent uniform square-root bound remains open. [Derivation and example](PHASE_HALL_HANDOFF.md) · [Lean source](VernierHall.lean) · [Joint Nucleus replay](NUCLEUS_HALL_REPLAY.txt)
