# Policy-3 Hall assignment and the Möbius band

Lean 4.35.0 checks the actual two-sided shell reduction and the implication
`UniformHallCap → VCancellation → RiemannHypothesis`. The only open premise
of this route is `UniformHallCap`. The proof uses no RH or GRH hypothesis
and imports no principal-window module. The Nucleus replay records the
source hashes, warning-as-error compilation, `leanchecker`, and the three
standard Lean axioms.

The graph pairs consecutive terms of the full increasing squarefree stream
coprime to 6. The parity of the number of terms through ⌊X/2⌋ determines
whether to skip the first band term. Opposite signs cancel. Equal signs give
positive and negative shell classes, with boundary weight at most two.
Their primitive rank is the sum of the two factor counts minus twice the
factor count of their gcd. Policy 3 permits equal ranks and the edges
4→2, 4→6, 8→6, 8→10, and 10→8 from positive to negative shells. The reverse
cut uses the transpose of this graph. The squared-center test uses exact
integers at radius 1.151√X.

## One matching from the two cut caps

At a fixed X, `HallCap X k` bounds the demand minus the distinct neighbors
of every set on each side by k. Lean constructs the two injective assignments
into actual neighbors plus k distinct spare slots. Take the assignment from
the larger side and discard its spare-slot matches. The resulting matching
misses at most k shells on the larger side and at most k on the smaller
side, since both sides have the same number of matched shells. Lean bounds
the signed band by 2k + 2 and converts from integer to real cutoffs.

## Actual cuts

For disjoint selected core demands Aᵢ and an outside set O, put Uᵢ = N(Aᵢ)
and F = N(O). Lean proves the cut excess is

```text
∑ᵢ |Aᵢ| − |⋃ᵢ Uᵢ| + |O| − |F ∖ ⋃ᵢ Uᵢ|.
```

Core demand can be partitioned while its neighbor sets overlap. The formula
counts each shared supply shell once. If cluster supplies are disjoint,
their signed charges add, and the outside term uses only the remaining
neighbors. Bounds on individual cuts do not bound a union when those cuts
share supply.

The finite audit joins 28 actual cores at eight saved Scout cutoffs with
the corresponding full-graph match counts. It reproduces the exact positive
defect and computes the reverse defect from the same matching size. The
largest observed residual divided by the integer square-root budget in
this table is 12,530 / 16,111 ≈ 0.778.

| X | Core charge | Outside − fresh | Positive defect | Negative defect | Absolute residual / budget |
|---:|---:|---:|---:|---:|---:|
| 250,000,001 | 2,391 | 150 − 108 | 2,433 | 3,135 | 11,137 / 15,811 |
| 258,284,003 | 2,694 | 193 − 158 | 2,729 | 3,282 | 12,023 / 16,071 |
| 259,573,633 | 3,001 | 198 − 168 | 3,031 | 3,233 | 12,530 / 16,111 |
| 260,000,000 | 2,769 | 187 − 150 | 2,806 | 2,829 | 11,271 / 16,124 |
| 275,000,000 | 2,574 | 536 − 458 | 2,652 | 2,912 | 11,129 / 16,583 |
| 350,000,000 | 2,938 | 163 − 120 | 2,981 | 2,116 | 10,194 / 18,708 |
| 450,000,000 | 2,169 | 427 − 332 | 2,264 | 3,362 | 11,252 / 21,213 |
| 500,000,000 | 1,756 | 593 − 525 | 1,824 | 2,063 | 7,775 / 22,360 |

At the tight cutoff, the rank-4 competition term is 136,027 and the other
ranks contribute −132,996 after overlap accounting. For the same witness,
removing only the interior supply first credited to the higher ranks
raises the measured charge from 3,031 to 101,449. This deletion exceeds
the allowance at every saved cutoff. The outside charge alone cannot
account for that loss. Its measured value at the tight cutoff is 30.

The X = 3,000 test rebuilds two cores with 32 demands and 33 distinct
neighbors. Counting the shared shell (2267, 2269) once gives −1. The two
individual deficits add to −2. This is a regression for union accounting.

## Uniform estimate still open

For each ε > 0, a single Cε must bound the signed aggregate above by
Cε X^(1/2+ε), for every X and every cut in either orientation. The arithmetic
step is a joint lower estimate for the distinct negative supply within
the selected neighborhoods together with the fresh outside supply, and
the transposed version. The saved accounting constrains the shape of such
an estimate. Absolute values of the rank or core charges discard the
cancellation that makes the measured deficits small. The finite audit
does not establish an asymptotic bound.

## Replay

- [Lean source](Policy3BandHall.lean) and [Nucleus receipt](NUCLEUS_REPLAY.txt)
- [Finite audit and input digests](saved-cut-audit.json)
- [Audit script](audit_saved_cuts.py) for the three local Scout data directories
- [Warning-as-error replay script](replay_nucleus.py) for the six Lean sources

To reproduce the Lean kernel replay, place the six source files listed in
the receipt in one directory. With Lean 4.35.0 and the Mathlib commit in
the receipt, add that directory and the Mathlib build library paths to
`LEAN_PATH`. Run `lean -j1 -DwarningAsError=true -o MODULE.olean MODULE.lean`
and `leanchecker MODULE` in the receipt order. The existing imports are
`CrystalBridge` from `farey-character-bridge`, `LargePairBoundary` and
`EndpointSurplusBound` from `prime-switch`, and the two overlap files
from `hall-overlap` in the FVLT repository.
