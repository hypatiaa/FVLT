# Joined García and principal-window replay inputs

The common environment is Lean 4.33.1, release commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. The replay compiles each
module with `-j1 --trust=0 -DwarningAsError=true` and runs `leanchecker`.

- The upstream principal window uses [Alpöge's extracted Lean at `a6ac91a`](https://github.com/TomasOrtega/RH/tree/a6ac91a412dcbaab31801355ec5707024a71bf65/extracted/lean).
- `PrincipalBand`, `PrincipalHost`, and `FixedCharacterBand` use the checked [FVLT principal-window package at `deb26a3`](https://github.com/hypatiaa/FVLT/tree/deb26a3905cb970c061850d12080239f3b73f903/Lean/projects/square-root-cancellation/principal-window).
- `Verified`, `CoherentEnergyMeasure`, `CoherentEnergyRHBridge`, and their compatibility imports use the prior [Lean 4.33.1 energy port at `8370e7a`](https://github.com/hypatiaa/FVLT/tree/8370e7a4e1fb87caf50404b767b7d9af6c3eec19/Lean/projects/energy-joint-433).
- The eight García and signed-convolution files and the rational slot come from the [García prime-torus bridge at `3551736`](https://github.com/hypatiaa/FVLT/tree/355173690b06890629dfb0c1424af4f6fe2ba82c/Lean/projects/garcia-prime-torus-erh-bridge). The file `statements_only/ExtendedRiemannHypothesis.lean` supplies the definition of the statement.
- `StatementPins.lean` comes from the [atlas source at `ea6e4b4`](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/ea6e4b4df6686f9b9e8cb161be367856c871d6f1/StatementPins.lean).

To recreate the Scout package, place the following files in `src/`:

- `ExtendedRiemannHypothesis.lean`, `StatementPins.lean`, `Slot01_ERH_Atlas_Equiv.lean`
- `GarciaPairs.lean`, `SquarefreeBase.lean`, `CoprimeSquarefree.lean`, `PairHeight.lean`, `DenominatorPairs.lean`, `GarciaBalance.lean`, `PrimeConvolutionStage2.lean`, `GarciaPrimeTorusBridge.lean`
- `JoinedPrincipalGarcia.lean`, `IntegerReciprocalBand.lean`, `ReciprocalGarciaBand.lean`

Run `python3 prepare-port.py` once in the scratch package before compiling.
It removes the unused general-ERH theorem stub while preserving its proposition.
It also omits the two unused one-sided-scalar declarations, for which the older
energy build has no source theorem. The older `Ideal.absNorm` interface requires
`Module.Free ℤ` on the two abstract rings used by the rational slot's private
norm-preservation lemma. `prepare-port.py` adds those inferred instances.
The finite pair-count sources use the older names `Finset.prod_le_prod`
and `if_pos` for the same product and conditional rewrites.

Run `bash replay-scout.sh` with the published principal and energy dependencies
already built for Lean 4.33.1. The script accepts `REFERENCE_TREE`,
`ENERGY_BUILD`, `PRINCIPAL_BUILD`, and `MATHLIB_TREE` as environment variables.
On Scout they default to the existing reference trees from the prior replays.
