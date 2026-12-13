# Extension status — 13 December 2026

## Environment and base

- Host: Scout (`/home/saphir/prime-hierarchy-extension-20261213`).
- Lean: 4.34.1, `x86_64-unknown-linux-gnu`, commit `5045d0056413266e57c625dcd7c365b10e377c52`.
- Mathlib: `d13f23b723b8a846827a245b89c10fc7d3f11612`, reused from an existing checkout; no isolated environment was created.
- Base source: Revision 2 `PrimeHierarchy.zip`. All original SHA-256 checks pass, and the original 15 Lean modules were not edited.

## New verified modules

### `FVLT/DiagonalClassification.lean`

Proves `anti_surjective_image`:

```
anti e '' {f : ℕ → Formula | Function.Surjective f} = (arithmetic e).totalᶜ
```

Together with the existing `anti_omitted`, this gives the converse diagonal classification for arbitrary surjective listings. The construction is noncomputable and uses finite disagreement sets, a least-unused-index recursion, and a fill-in listing.

### `FVLT/ConstructibleInitial.lean`

Provides foundational, kernel-checked infrastructure only:

- the Ackermann model `hfMem` of hereditarily finite sets, using `Finset.equivBitIndices`;
- well-foundedness, extensionality, irreflexivity, and the empty-set computation;
- a first-order membership-formula syntax and semantics with hereditarily finite parameters;
- `ordinalCode` and arithmetic formula helpers `conjunction`, `bindConst`.

### `FVLT/PowerGraph.lean` (Astra)

Provides `graphAt_iff`:

```
holds (graphAt i j) v ↔ v j = 2 ^ v i
```

The file uses `Mathlib.Logic.Godel.GodelBetaFunction` and compiles unchanged in the pinned Lean 4.34.1/Mathlib environment.

### `FVLT/BitArithmeticClosed.lean`

Combines Astra's power-of-two graph with the bit-membership reduction:

```
pow2Arithmetic : Pow2Arithmetic
bitArithmetic  : BitArithmetic
```

Thus Ackermann bit membership is now arithmetized outright, not merely conditionally.

### `FVLT/OrdinalCodes.lean`

Identifies the Ackermann coding of the finite von Neumann ordinals. Since

```
ordinalCode n = ∑ k ∈ range n, 2 ^ (ordinalCode k),
```
the bit-index characterization gives

```
Finset.equivBitIndices (ordinalCode n) =
  (Finset.range n).image ordinalCode
```

and therefore

```
hfMem (ordinalCode k) (ordinalCode n) ↔ k < n.
```

The module also proves `StrictMono ordinalCode` and injectivity.

### `FVLT/OrdinalGraph.lean`

Arithmetizes the ordinal-code input conversion. It adapts the β-function sequence coding from `PowerGraph.lean` to the recurrence

```
a₀ = 0,    a(i+1) = a(i) + 2 ^ a(i)
```

and proves

```
ordGraphAt_iff :
  holds (ordGraphAt i j) v ↔ v j = ordinalCode (v i)
```

together with `ordinalGraphArithmetic : OrdinalGraphArithmetic`. Thus both the power-of-two graph and the ordinal-code graph are available as arithmetic formulas.

## What is not proved

This extension does **not** yet prove `S_{ω+1} = H` and does not implement Gödel's `L`. In particular:

- membership-language definitions of addition and multiplication on ordinal codes have not been constructed;
- the interpretation of ordinary arithmetic on ordinal codes needed for the reverse inclusion has not been constructed;
- the bidirectional satisfaction transfer and final stage identification remain open;
- no condensation, gap, `ω₁^L`, or forcing result has been formalized.

The exact remaining milestone is therefore still open. The verified foundational module must not be cited as a constructibility implementation.

## Verification

`verify_extension.sh` compiles 22 modules with warnings treated as errors, replays all 22 through `leanchecker`, and audits 163 named results. The only axioms are `propext`, `Classical.choice`, and `Quot.sound`. A source scan rejects `sorry`, `admit`, and new `axiom` declarations in the extension files.

`Oracle_Diagonals.tex` was reviewed as a possible future oracle-relative extension; it is not used by these modules.