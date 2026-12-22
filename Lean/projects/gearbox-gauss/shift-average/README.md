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

## Replay

Use Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679` with its imports built. From that Mathlib checkout run

```sh
lake env bash /absolute/path/to/shift-average/replay.sh
python3 /absolute/path/to/shift-average/checks.py
```

The script copies the four sources into an empty temporary directory, checks [hashes](SHA256SUMS), compiles in order and runs leanchecker on each module with imports. The two new files use warnings as errors. [Replay log](replay.txt) records the module checks and endpoint axiom reports. Imported Mathlib was taken from its pinned cache. The [Python checks](checks.txt) independently test 11,979 exact rational word pairs and 284 complex matrix entries, including reversed-shift negative controls.
