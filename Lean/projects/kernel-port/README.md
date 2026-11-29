# Kernel-port Lean sources for 15 kernel v3.4.1 items

**What this is.** Lean sources from the October 2026 kernel port (`FVLT_FORMALIZATION_v0_1_20261028`, its stage-2 source snapshot). Until now they were cited only from local copies. The native-item Lean coverage audit of 28 November 2026 listed **15 kernel items** under "Local source to link".

**Where each one sits.** The table below gives every cited declaration with its public path:
- **55 modules** are added in this folder;
- **8** were already public under `Lean/theorems/`, byte-identical (`replay/reused_public.txt`).

**Scope.** These links record where formal content lives. Each item's coverage label ("reviewed statement covered" or "component or finite case covered") and its remaining scope are as stated in the audit. A link does not change any kernel status.

## Replay (membrane, 2026-11-28)

**Toolchain.** Lean 4.35.0, with Mathlib and the packages of the v36 library (Mathlib 56a00585).

**The closure.** The 33 linked modules have a 79-module import closure (`replay/build_order.txt`). Of those 79:
- **71 built** from the snapshot sources: rc 0, no `sorry`, no warnings;
- **8 reused** from v36's built oleans, because their sources are byte-identical;
- **16 are Rule 30 Prize kit modules** (`Ruliology.CellularAutomata.*`). They are third-party and **not included here**.
  - Their snapshot sha256 are in `replay/kit_deps.txt`.
  - They were built from the snapshot copies. Two of them, `Rule30BlackRuns` and `Rule30Coupled`, differ from the v36 kit copy.
  - Only `FVLTRule30WindowBridgeV1` and its dependants (`FVLTPeriodicTailBridgeV1`, `FVLTFiniteMeasurementV1`, `FVLTDFTPeriodAverageV1`, `FVLTDFTPeriodMaskV1`) need them.

**Kernel replay.** `leanchecker` on all 33 linked modules: rc 0 (`replay/REPLAY_RESULTS.txt`).

**Axioms.** `AxiomAudit.lean` collects the axioms of every constant declared in the 33 linked modules: **840 constants, none outside {propext, Classical.choice, Quot.sound}** (`replay/AxiomAudit.log`).

**Scripts.** `replay/replay_build.sh` is the build script that was run.

## Items and declarations

| Kernel item | Declaration | Source |
|---|---|---|
| [DEF-3.4-ZETA-ANGLE](https://hypatiaa.github.io/FVLT/kernel-atlas/#DEF-3.4-ZETA-ANGLE) | `zeta` | [FVLTVernierZetaV1.lean](FVLTVernierZetaV1.lean#L9) |
| [DEF-3.4-ZETA-ANGLE](https://hypatiaa.github.io/FVLT/kernel-atlas/#DEF-3.4-ZETA-ANGLE) | `zeta_half_log` | [FVLTVernierZetaV1.lean](FVLTVernierZetaV1.lean#L37) |
| [DEF-3.4-ZETA-ANGLE](https://hypatiaa.github.io/FVLT/kernel-atlas/#DEF-3.4-ZETA-ANGLE) | `tanh_zeta` | [FVLTVernierZetaV1.lean](FVLTVernierZetaV1.lean#L47) |
| [DEF-3.4-ZETA-ANGLE](https://hypatiaa.github.io/FVLT/kernel-atlas/#DEF-3.4-ZETA-ANGLE) | `logForm_eq_artanh` | [FVLTArtanhRemainderV1.lean](FVLTArtanhRemainderV1.lean#L15) |
| [DEF-3.4-ZETA-ANGLE](https://hypatiaa.github.io/FVLT/kernel-atlas/#DEF-3.4-ZETA-ANGLE) | `shell_gt_one` | [FVLTVernierZetaV1.lean](FVLTVernierZetaV1.lean#L15) |
| [DEF-3.5-VERNIER-RATIO](https://hypatiaa.github.io/FVLT/kernel-atlas/#DEF-3.5-VERNIER-RATIO) | `ratio` | [FVLTVernierZetaV1.lean](FVLTVernierZetaV1.lean#L8) |
| [DEF-3.5-VERNIER-RATIO](https://hypatiaa.github.io/FVLT/kernel-atlas/#DEF-3.5-VERNIER-RATIO) | `exp_two_zeta` | [FVLTVernierZetaV1.lean](FVLTVernierZetaV1.lean#L42) |
| [DEF-3.5-VERNIER-RATIO](https://hypatiaa.github.io/FVLT/kernel-atlas/#DEF-3.5-VERNIER-RATIO) | `ratio_720` | [FVLTVernierOrderV1.lean](FVLTVernierOrderV1.lean#L48) |
| [DEF-3.5-VERNIER-RATIO](https://hypatiaa.github.io/FVLT/kernel-atlas/#DEF-3.5-VERNIER-RATIO) | `zeta_720_log` | [FVLTVernierOrderV1.lean](FVLTVernierOrderV1.lean#L49) |
| [DEF-3.5-VERNIER-RATIO](https://hypatiaa.github.io/FVLT/kernel-atlas/#DEF-3.5-VERNIER-RATIO) | `tanh_zeta_720` | [FVLTVernierOrderV1.lean](FVLTVernierOrderV1.lean#L51) |
| [RMK-9.7k-LOCAL-COMB-INVARIANT](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7k-LOCAL-COMB-INVARIANT) | `LocalComb` | [FVLTDivisorCombV1.lean](FVLTDivisorCombV1.lean#L13) |
| [RMK-9.7k-LOCAL-COMB-INVARIANT](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7k-LOCAL-COMB-INVARIANT) | `localComb_card` | [FVLTDivisorCombV1.lean](FVLTDivisorCombV1.lean#L34) |
| [RMK-9.7k-LOCAL-COMB-INVARIANT](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7k-LOCAL-COMB-INVARIANT) | `selection_independent` | [FVLTDivisorCombV1.lean](FVLTDivisorCombV1.lean#L38) |
| [RMK-9.7k-LOCAL-COMB-INVARIANT](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7k-LOCAL-COMB-INVARIANT) | `unit_comb_card` | [FVLTDivisorCombV1.lean](FVLTDivisorCombV1.lean#L52) |
| [RMK-9.7k-LOCAL-COMB-INVARIANT](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7k-LOCAL-COMB-INVARIANT) | `membership_iff_agree_off_prime` | [FVLTDivisorCombV1.lean](FVLTDivisorCombV1.lean#L45) |
| [RMK-9.7k-LOCAL-COMB-INVARIANT](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7k-LOCAL-COMB-INVARIANT) | `sum_caps_eq_omega` | [FVLTDivisorCombV1.lean](FVLTDivisorCombV1.lean#L29) |
| [RMK-9.7k-LOCAL-COMB-INVARIANT](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7k-LOCAL-COMB-INVARIANT) | `card_comb` | [FVLTLocalCombV1.lean](FVLTLocalCombV1.lean#L76) |
| [RMK-9.7k-LOCAL-COMB-INVARIANT](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7k-LOCAL-COMB-INVARIANT) | `inComb_iff_strands` | [FVLTLocalCombV1.lean](FVLTLocalCombV1.lean#L84) |
| [RMK-9.7k-LOCAL-COMB-INVARIANT](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7k-LOCAL-COMB-INVARIANT) | `card_independent` | [FVLTLocalCombV1.lean](FVLTLocalCombV1.lean#L80) |
| [SEC-8.3-PRIMORIAL-SAMPLING](https://hypatiaa.github.io/FVLT/kernel-atlas/#SEC-8.3-PRIMORIAL-SAMPLING) | `meet_is_intersection` | [FVLTAtlasLatticeV1.lean](FVLTAtlasLatticeV1.lean#L52) |
| [SEC-8.3-PRIMORIAL-SAMPLING](https://hypatiaa.github.io/FVLT/kernel-atlas/#SEC-8.3-PRIMORIAL-SAMPLING) | `inclusion_iff` | [FVLTAtlasLatticeV1.lean](FVLTAtlasLatticeV1.lean#L26) |
| [SEC-8.3-PRIMORIAL-SAMPLING](https://hypatiaa.github.io/FVLT/kernel-atlas/#SEC-8.3-PRIMORIAL-SAMPLING) | `card_divisor` | [FVLTAtomLatticeV1.lean](FVLTAtomLatticeV1.lean#L61) |
| [DEF-B.1.1-STRUCTURAL-UNIT-COVER](https://hypatiaa.github.io/FVLT/kernel-atlas/#DEF-B.1.1-STRUCTURAL-UNIT-COVER) | `primeMove_lt` | [FVLTOmegaV1.lean](FVLTOmegaV1.lean#L89) |
| [DEF-B.1.1-STRUCTURAL-UNIT-COVER](https://hypatiaa.github.io/FVLT/kernel-atlas/#DEF-B.1.1-STRUCTURAL-UNIT-COVER) | `primeMove_no_intermediate` | [FVLTOmegaV1.lean](FVLTOmegaV1.lean#L98) |
| [DEF-B.1.1-STRUCTURAL-UNIT-COVER](https://hypatiaa.github.io/FVLT/kernel-atlas/#DEF-B.1.1-STRUCTURAL-UNIT-COVER) | `inclusion_iff` | [FVLTAtlasLatticeV1.lean](FVLTAtlasLatticeV1.lean#L26) |
| [DEF-B.1.1-STRUCTURAL-UNIT-COVER](https://hypatiaa.github.io/FVLT/kernel-atlas/#DEF-B.1.1-STRUCTURAL-UNIT-COVER) | `primeMove_iff_covers` | [FVLTHasseGraphV1.lean](FVLTHasseGraphV1.lean#L24) |
| [DEF-B.1.1-STRUCTURAL-UNIT-COVER](https://hypatiaa.github.io/FVLT/kernel-atlas/#DEF-B.1.1-STRUCTURAL-UNIT-COVER) | `lower` | [FVLTArithmeticMovesV1.lean](FVLTArithmeticMovesV1.lean#L75) |
| [RMK-1.1-FFT-VS-FVLT](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-1.1-FFT-VS-FVLT) | `dft_h1Projector_mask` | [FVLTDFTPeriodMaskV1.lean](FVLTDFTPeriodMaskV1.lean#L71) |
| [RMK-1.1-FFT-VS-FVLT](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-1.1-FFT-VS-FVLT) | `P_deltaMod_ramanujanSum` | [FVLTRule30WindowBridgeV1.lean](FVLTRule30WindowBridgeV1.lean#L464) |
| [RMK-1.1-FFT-VS-FVLT](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-1.1-FFT-VS-FVLT) | `normalized_eq_character` | [FVLTInstrumentClockV1.lean](FVLTInstrumentClockV1.lean#L28) |
| [RMK-2.2e-FIBERED-DECOMPOSITION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-2.2e-FIBERED-DECOMPOSITION) | `split` | [FVLTCoprimeProductV1.lean](FVLTCoprimeProductV1.lean#L8) |
| [RMK-2.2e-FIBERED-DECOMPOSITION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-2.2e-FIBERED-DECOMPOSITION) | `merge` | [FVLTCoprimeProductV1.lean](FVLTCoprimeProductV1.lean#L12) |
| [RMK-2.2e-FIBERED-DECOMPOSITION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-2.2e-FIBERED-DECOMPOSITION) | `productOrderIso` | [FVLTCoprimeProductV1.lean](FVLTCoprimeProductV1.lean#L42) |
| [RMK-2.2e-FIBERED-DECOMPOSITION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-2.2e-FIBERED-DECOMPOSITION) | `merge_split` | [FVLTCoprimeProductV1.lean](FVLTCoprimeProductV1.lean#L15) |
| [RMK-2.2e-FIBERED-DECOMPOSITION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-2.2e-FIBERED-DECOMPOSITION) | `split_merge` | [FVLTCoprimeProductV1.lean](FVLTCoprimeProductV1.lean#L20) |
| [RMK-2.2e-FIBERED-DECOMPOSITION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-2.2e-FIBERED-DECOMPOSITION) | `unique_factorization` | [FVLTCoprimeProductV1.lean](FVLTCoprimeProductV1.lean#L56) |
| [RMK-2.2e-FIBERED-DECOMPOSITION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-2.2e-FIBERED-DECOMPOSITION) | `cover_split_iff` | [FVLTCoprimeProductV1.lean](FVLTCoprimeProductV1.lean#L71) |
| [RMK-2.2e-FIBERED-DECOMPOSITION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-2.2e-FIBERED-DECOMPOSITION) | `adjacent_split_iff` | [FVLTCoprimeProductV1.lean](FVLTCoprimeProductV1.lean#L78) |
| [RMK-2.2e-FIBERED-DECOMPOSITION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-2.2e-FIBERED-DECOMPOSITION) | `productGraphIso` | [FVLTCoprimeHasseV1.lean](FVLTCoprimeHasseV1.lean#L8) |
| [RMK-2.2e-FIBERED-DECOMPOSITION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-2.2e-FIBERED-DECOMPOSITION) | `vertex_count` | [FVLTCoprimeHasseV1.lean](FVLTCoprimeHasseV1.lean#L31) |
| [RMK-2.2e-FIBERED-DECOMPOSITION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-2.2e-FIBERED-DECOMPOSITION) | `basisComplementIso` | [FVLTCoprimeHasseV1.lean](FVLTCoprimeHasseV1.lean#L35) |
| [RMK-2.2e-FIBERED-DECOMPOSITION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-2.2e-FIBERED-DECOMPOSITION) | `fused_vertex_count` | [FVLTCoprimeHasseV1.lean](FVLTCoprimeHasseV1.lean#L39) |
| [RMK-3.6-GEOMETRIC-CONTENT](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-3.6-GEOMETRIC-CONTENT) | `exp_two_zeta` | [FVLTVernierZetaV1.lean](FVLTVernierZetaV1.lean#L42) |
| [RMK-3.6-GEOMETRIC-CONTENT](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-3.6-GEOMETRIC-CONTENT) | `tanh_zeta` | [FVLTVernierZetaV1.lean](FVLTVernierZetaV1.lean#L47) |
| [RMK-3.6-GEOMETRIC-CONTENT](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-3.6-GEOMETRIC-CONTENT) | `factorial_relative_asymptotic` | [FVLTVernierAsymptoticV1.lean](FVLTVernierAsymptoticV1.lean#L58) |
| [RMK-3.6-GEOMETRIC-CONTENT](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-3.6-GEOMETRIC-CONTENT) | `relative_remainder` | [FVLTArtanhRemainderV1.lean](FVLTArtanhRemainderV1.lean#L79) |
| [RMK-3.6-GEOMETRIC-CONTENT](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-3.6-GEOMETRIC-CONTENT) | `relative_error_bounds` | [FVLTVernierErrorV1.lean](FVLTVernierErrorV1.lean#L19) |
| [RMK-3.6-GEOMETRIC-CONTENT](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-3.6-GEOMETRIC-CONTENT) | `fourth_factorial_error` | [FVLTVernierLowerErrorV1.lean](FVLTVernierLowerErrorV1.lean#L43) |
| [RMK-3.6-GEOMETRIC-CONTENT](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-3.6-GEOMETRIC-CONTENT) | `factorial_precision` | [FVLTVernierErrorV1.lean](FVLTVernierErrorV1.lean#L52) |
| [RMK-II.5d-FAREY-FACTORIAL-RESOLUTION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-II.5d-FAREY-FACTORIAL-RESOLUTION) | `shell` | [FVLTAtlasLatticeV1.lean](FVLTAtlasLatticeV1.lean#L82) |
| [RMK-II.5d-FAREY-FACTORIAL-RESOLUTION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-II.5d-FAREY-FACTORIAL-RESOLUTION) | `shell_at_most_index` | [FVLTAtlasLatticeV1.lean](FVLTAtlasLatticeV1.lean#L92) |
| [RMK-II.5d-FAREY-FACTORIAL-RESOLUTION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-II.5d-FAREY-FACTORIAL-RESOLUTION) | `shell_minimal` | [FVLTAtlasLatticeV1.lean](FVLTAtlasLatticeV1.lean#L89) |
| [RMK-II.5d-FAREY-FACTORIAL-RESOLUTION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-II.5d-FAREY-FACTORIAL-RESOLUTION) | `shell_contains` | [FVLTAtlasLatticeV1.lean](FVLTAtlasLatticeV1.lean#L86) |
| [RMK-II.5d-FAREY-FACTORIAL-RESOLUTION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-II.5d-FAREY-FACTORIAL-RESOLUTION) | `shell_one` | [FVLTAtlasLatticeV1.lean](FVLTAtlasLatticeV1.lean#L95) |
| [DEF-8.35-SPINOR-AND-TENSOR-SECTORS](https://hypatiaa.github.io/FVLT/kernel-atlas/#DEF-8.35-SPINOR-AND-TENSOR-SECTORS) | `omega` | [FVLTOmegaV1.lean](FVLTOmegaV1.lean#L8) |
| [DEF-8.35-SPINOR-AND-TENSOR-SECTORS](https://hypatiaa.github.io/FVLT/kernel-atlas/#DEF-8.35-SPINOR-AND-TENSOR-SECTORS) | `rank` | [FVLTOmegaV1.lean](FVLTOmegaV1.lean#L55) |
| [DEF-8.35-SPINOR-AND-TENSOR-SECTORS](https://hypatiaa.github.io/FVLT/kernel-atlas/#DEF-8.35-SPINOR-AND-TENSOR-SECTORS) | `primeMove_rank_succ` | [FVLTOmegaV1.lean](FVLTOmegaV1.lean#L79) |
| [RMK-9.7f-BASIS-COMPLEMENT-CONGRUENCE](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7f-BASIS-COMPLEMENT-CONGRUENCE) | `productOrderIso` | [FVLTCoprimeProductV1.lean](FVLTCoprimeProductV1.lean#L42) |
| [RMK-9.7f-BASIS-COMPLEMENT-CONGRUENCE](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7f-BASIS-COMPLEMENT-CONGRUENCE) | `cover_split_iff` | [FVLTCoprimeProductV1.lean](FVLTCoprimeProductV1.lean#L71) |
| [RMK-9.7f-BASIS-COMPLEMENT-CONGRUENCE](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7f-BASIS-COMPLEMENT-CONGRUENCE) | `productGraphIso` | [FVLTCoprimeHasseV1.lean](FVLTCoprimeHasseV1.lean#L8) |
| [RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION) | `raise` | [FVLTColoredMovesV1.lean](FVLTColoredMovesV1.lean#L36) |
| [RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION) | `lower_after_raise` | [FVLTColoredMovesV1.lean](FVLTColoredMovesV1.lean#L85) |
| [RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION) | `raise_partial_commute` | [FVLTPartialMovesV1.lean](FVLTPartialMovesV1.lean#L20) |
| [RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION) | `up_eq_arithmetic_raise` | [FVLTArithmeticPartialMovesV1.lean](FVLTArithmeticPartialMovesV1.lean#L29) |
| [RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION) | `coordinates_raise` | [FVLTArithmeticMovesV1.lean](FVLTArithmeticMovesV1.lean#L57) |
| [RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION) | `coordinateEquiv` | [FVLTCoordinateEquivalenceV1.lean](FVLTCoordinateEquivalenceV1.lean#L40) |
| [RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION) | `divisorBoxIso` | [FVLTFinitePrimeProductV1.lean](FVLTFinitePrimeProductV1.lean#L74) |
| [RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION) | `raise_basis_actual` | [FVLTHassePrimeOperatorsV1.lean](FVLTHassePrimeOperatorsV1.lean#L82) |
| [RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION) | `lower_basis` | [FVLTHassePrimeOperatorsV1.lean](FVLTHassePrimeOperatorsV1.lean#L44) |
| [RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION) | `doubledWeight` | [FVLTHassePrimeOperatorsV1.lean](FVLTHassePrimeOperatorsV1.lean#L68) |
| [RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION) | `weight_bounds` | [FVLTHassePrimeOperatorsV1.lean](FVLTHassePrimeOperatorsV1.lean#L97) |
| [RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION) | `weight_basis` | [FVLTHasseWeightOperatorV1.lean](FVLTHasseWeightOperatorV1.lean#L31) |
| [RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION) | `raising_basis_string` | [FVLTHasseSharpNilpotenceV1.lean](FVLTHasseSharpNilpotenceV1.lean#L73) |
| [RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION) | `standardTriple` | [FVLTDivisorSl2TripleV1.lean](FVLTDivisorSl2TripleV1.lean#L34) |
| [RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION) | `highest_weight` | [FVLTDivisorSl2TripleV1.lean](FVLTDivisorSl2TripleV1.lean#L51) |
| [RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION) | `lowest_weight` | [FVLTDivisorSl2TripleV1.lean](FVLTDivisorSl2TripleV1.lean#L62) |
| [RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION) | `raising_commute` | [FVLTDivisorCrossPrimeSpinV1.lean](FVLTDivisorCrossPrimeSpinV1.lean#L96) |
| [RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION) | `mixed_commute` | [FVLTDivisorCrossPrimeSpinV1.lean](FVLTDivisorCrossPrimeSpinV1.lean#L111) |
| [RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION) | `weights_commute` | [FVLTDivisorCrossPrimeSpinV1.lean](FVLTDivisorCrossPrimeSpinV1.lean#L125) |
| [RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION) | `string_dimension` | [FVLTDivisorLadderEmbeddingV1.lean](FVLTDivisorLadderEmbeddingV1.lean#L85) |
| [RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION) | `tensorToDivisor` | [FVLTPrimeTensorRealizationV1.lean](FVLTPrimeTensorRealizationV1.lean#L35) |
| [RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION) | `tensor_to_divisor_basis` | [FVLTPrimeTensorRealizationV1.lean](FVLTPrimeTensorRealizationV1.lean#L38) |
| [RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION) | `tensor_raising_actual` | [FVLTPrimeTensorRealizationV1.lean](FVLTPrimeTensorRealizationV1.lean#L166) |
| [RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION) | `actual_up` | [FVLTPrimeCoordinateMovesV1.lean](FVLTPrimeCoordinateMovesV1.lean#L49) |
| [NOTE-9.7m-POSITION-AWARENESS](https://hypatiaa.github.io/FVLT/kernel-atlas/#NOTE-9.7m-POSITION-AWARENESS) | `localComb_card` | [FVLTDivisorCombV1.lean](FVLTDivisorCombV1.lean#L34) |
| [NOTE-9.7m-POSITION-AWARENESS](https://hypatiaa.github.io/FVLT/kernel-atlas/#NOTE-9.7m-POSITION-AWARENESS) | `selection_independent` | [FVLTDivisorCombV1.lean](FVLTDivisorCombV1.lean#L38) |
| [NOTE-9.7m-POSITION-AWARENESS](https://hypatiaa.github.io/FVLT/kernel-atlas/#NOTE-9.7m-POSITION-AWARENESS) | `values_injective` | [FVLTPairwiseHasseDistanceV1.lean](FVLTPairwiseHasseDistanceV1.lean#L11) |
| [NOTE-9.7m-POSITION-AWARENESS](https://hypatiaa.github.io/FVLT/kernel-atlas/#NOTE-9.7m-POSITION-AWARENESS) | `decode_encode` | [FVLTDivisorAtlasV1.lean](FVLTDivisorAtlasV1.lean#L40) |
| [RMK-9.3g-UNIT-FLOOR](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-9.3g-UNIT-FLOOR) | `atom_one_unique` | [FVLTAtomLatticeV1.lean](FVLTAtomLatticeV1.lean#L77) |
| [RMK-1.5c-SAME-DIVISOR-TWO-READOUTS](https://hypatiaa.github.io/FVLT/kernel-atlas/#RMK-1.5c-SAME-DIVISOR-TWO-READOUTS) | `basisComplementIso` | [FVLTCoprimeHasseV1.lean](FVLTCoprimeHasseV1.lean#L35) |
