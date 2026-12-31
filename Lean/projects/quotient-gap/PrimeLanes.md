# Multiprime lane refinement

[Lean source](PrimeLanes.lean) · [Kernel replay](PrimeLanes.log) · [Binary split](LaneFold.md) · [Truncation](LaneTail.md) · [Abel comparison](LaneAbel.md) · [Prefix transfer](LanePeel.md)

## What changes when the prime changes?

For a finite set and complex weights z, let H(q) sum the squared absolute values of the residue-class totals modulo q. The signed interference exposed by refining q to qp is

$$C(q,p)=H(q)-H(qp).$$

A negative value means destructive interference between children. The theorem `PrimeLanes.squares` identifies residue energy with the ordered-pair sum for positive q. Its proof adapts `LaneAbel.squares`. Theorems `split_eq`, `order_independent` and `telescope` give the accounting for arbitrary real pair weights. Every refinement list with product M has cumulative cost H(q) − H(qM).

## Exact Möbius witness

In (18,36] the lane 5 modulo 6 consists of 23, 29 and 35. At zero frequency their terms are −1/23, −1/29 and +1/35. The binary split keeps 23 and 35 together, postponing their negative contribution.

| Split | Signed contribution |
|---|---:|
| 6 → 12 | +24/23345 |
| 6 → 18, 30 or 42 | −34/23345 each |
| 12 → 24 | −58/23345 |

See `support`, `values`, `witness` and `binary_catches_up`. Two binary splits expose the same total here as one ternary split because both final partitions isolate all three sites.

## Implication for the open estimate

A change of order can help only through the quality or cost of an intermediate estimate when the endpoint is fixed. Counting negative splits alone discards the compensating terms. A useful comparison would fix the terminal modulus and bound each intermediate contribution with its actual signed remainder, including any costs of changing scale. LanePeel removes prime factors from prefix sums, whereas this decomposition partitions pairs by congruence. The uniform twisted prefix bounds needed by LanePeel remain open.

## Finite diagnostics outside Lean

For r in {1,5} modulo six, use μ(d) exp(−it log d)/d on (a,2a]. The scan used a in {60,120,240,480,900,960,1920,3840,7680,15360,30720} and t in {0,1,5,20,100,500}. Negative means less than −1e−10 times the diagonal energy. Of 132 cases, 57 had a nonnegative binary first split within tolerance. In 38 of those, at least one of 3, 5 and 7 gave a negative first split. All 38 had a later negative binary split. Across 39 within-lane sign shuffles the median corresponding count was 39. These observations supply no Möbius-specific saving.

## Replay

Lean 4.35.0 with Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Run from this directory with the matching Mathlib build on LEAN_PATH.

```sh
lean -o PrimeLanes.olean PrimeLanes.lean
LEAN_PATH="$PWD:$LEAN_PATH" leanchecker PrimeLanes
```

Source SHA-256 `892c016f30440b31696501d68fabdaa11c0d13127d265710ee8d0282e779a135`.
