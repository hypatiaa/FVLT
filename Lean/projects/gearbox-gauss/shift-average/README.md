# Gearbox word phases and shift averaging

This package proves the finite matrix identity in [Mele, Eisert and Bittel, *Optimal Approximate Quantum Fourier Transform*, v1](https://hexagonmath.org/pdf/2612.05861v1), §IV A and C, with the concrete phases of equations (12) and (13). The endpoint is equation (19) of Lemma IV.2. The proof uses the positive normalized Fourier operator `S` in [the existing Gearbox formalization](../general/GearboxMetaplecticGeneral.lean).

## The bridge

Write M = L² with L ≥ 2 and N = Mʳ with r ≥ 1. For x,y in Fin N, use zero-based indices. The input word Xⱼ is digit r−1−j of x and output word Yᵢ is digit i of y, counting from the least significant digit. All terms below are in turns. The two angle definitions multiply their respective sums by 2π.

| Region | Retained in Φ | Restored in R | Whole turns W |
| --- | --- | --- | --- |
| j < i | 0 | 0 | Yᵢ Xⱼ M^(i−j−1) |
| j = i | Yᵢ Xⱼ / M | 0 | 0 |
| j = i+1 | Yᵢ ⌊Xⱼ/L⌋ / (ML) | Yᵢ (Xⱼ mod L) / M² | 0 |
| j ≥ i+2 | 0 | Yᵢ Xⱼ / M^(j−i+1) | 0 |

The adjacent terms recombine because L² = M and Xⱼ = L⌊Xⱼ/L⌋ + Xⱼ mod L. The integral triangle gives the signed witness k = −W. This sign follows from Φ + R = 2πxy/N − 2πW. W need not be the floor of xy/N since the fractional terms can sum to more than one turn.

For example, take L = 2, r = 3 and x = y = 63. The retained part is 15/2 turns, the residual is 33/64 turns and W = 54. Their sum is 3969/64.

## Lean entry points

In [GearboxWordTurns.lean](GearboxWordTurns.lean), namespace `Ratioque.GearboxGauss.ShiftAverage.Words`:

- `reconstruct`, `pair_turns` and `product_turns` recover the register values and expand their product using the four regions above.
- `integer_turns` exhibits the signed integer. `eq14` applies `split_iff_turns` to establish the entrywise phase relation.
- `word_IV_2` proves the corrected average equals (tr(V†A)/N) S for every complex matrix A. The NeZero instance for the dimension supplies modular arithmetic. No phase identity is assumed.
- `binary_size` and `binary_IV_2` specialize to b positive bits per half-word, s positive words, q = 2b and P = qs. This specialization requires only positivity of b and s.

[GearboxShiftAverage.lean](GearboxShiftAverage.lean) supplies the general shift identity. Its `V` is the matrix with entries exp(iΦ(x,y))/√N. Its `average` uses independent shifts u = x+a and v = y−t, including the correction in (18). The concrete proof uses neither the subtraction-defined residual nor a circuit assumption. Identifying V with an implemented gate sequence, bounding approximation error and proving gate complexity remain separate tasks. No RH assertion is used or derived.

## Coherent circuits

[GearboxCoherent.lean](GearboxCoherent.lean) uses finite complex matrices on named registers. The predicate `OK U` means U†U = I for a square matrix. The input A is the block of a supplied unitary U obtained by initializing its workspace to w and projecting onto w. A block equality is an amplitude statement. It does not assert that the ancillas always return to zero.

### Direct shifts

Prepare two independent uniform registers a and t, apply the controlled branch, then apply the adjoint preparation. The branch multiplies by exp(i(Φ(x,t)+R(x,t))), adds a, calls B, multiplies by exp(−i(Φ(a,v)+R(a,v))) and adds t. The theorem `uniform_preparation` permits any unitary with constant first column 1/√N. The default preparation uses the Gearbox Fourier matrix.

For a block B[v,u] = c exp(iR(u,v)) A[v,u], `shifts_block` yields exactly c times the corrected average (19). The following cases have different hypotheses.

- `corrected_shifts` gives unit scale if a unitary encoding the joint correction at unit scale is supplied. The proof never treats arbitrary entrywise phase multiplication as a unitary gate.
- `direct_full` uses the original U at unit scale when Φ is the full angle and R = 0.
- `joint_block` and `direct` construct a unitary from U for arbitrary valid splits. Copy the basis label u into a blank memory by reversible addition, act on the data with U, apply the joint phase using u and v, then apply the inverse Fourier transform to memory. Projecting that register onto zero gives the amplitude factor c = 1/√N. This is a property of this construction.

### Exact reference circuit

Prepare a uniform u, add u into a fresh register, call U there and apply exp(−iΦ(u,v)). Unprepare the two registers. Their zero amplitude with workspace w is tr(V†A)/N. Applying S on a separate data register therefore realizes (19) exactly. The theorem `path_identity` identifies the individual summands under u = x+a and v = y−t. The endpoint `square_circuits` proves unitarity and compares both blocks for every square radix using `Words.eq14`.

This reference uses S on the data register. It gives a specification against which to test other implementations. It does not synthesize a cheaper Fourier transform. The Taylor method in §IV D, elementary gate synthesis, approximation error and complexity bounds remain open here.

## Replay

Use Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679` with its imports built. From that Mathlib checkout run

```sh
lake env bash /absolute/path/to/shift-average/replay.sh
python3 /absolute/path/to/shift-average/checks.py
OPENBLAS_NUM_THREADS=1 python3 /absolute/path/to/shift-average/circuit_checks.py
```

The script copies the five Lean sources into an empty temporary directory, checks [hashes](SHA256SUMS), compiles in order and runs leanchecker on each module with imports. The three shift-average modules use warnings as errors. [Replay log](replay.txt) records the module checks and endpoint axiom reports. Imported Mathlib was taken from its pinned cache. The [Python checks](checks.txt) independently test 11,979 exact rational word pairs and 284 complex matrix entries, including reversed-shift negative controls.

[Independent NumPy simulations](circuit_checks.txt) test both circuits with a two-dimensional workspace at N = 4, 9, 16 and 81. Each also tests the reversed output shift as a negative control.

[Word gates and sharp omitted phase](word-gates/README.md)
