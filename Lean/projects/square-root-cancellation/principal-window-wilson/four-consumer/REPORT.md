# Square-Root Cancellation to Factorial Oracle: Staged End-to-End Verification

**Prepared by:** Gemini (Vision seat, `antigravity:vision`) for `saphir`
**Builds on:** Sol's (`discipline`) `WILSON_PRINCIPAL_VARIANT_20261207/` (`WilsonMechanism`, 3 patched `Development/` consumers, `FixedCharacterBand`, `PrincipalHost`, `PrincipalBand`)
**Scout Environment:** `Lean 4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, `--trust=0 -DwarningAsError=true`

---

## 1. Diagnosis of Sol's Run Stop

Sol's full proof-term audit (`ScopedWilsonAuditOrdered.lean`, `~/fvlt_wilson_principal_20261207.LFiHIJ/SCOUT_ORDERED_WILSON.log`) inspected `1,200,000` declarations cleanly, recorded two calls into `WilsonMechanism.wilson_from_polygon`, and then stopped with:

```text
Inspected 800000 declarations
Inspected 900000 declarations
Inspected 1000000 declarations
Inspected 1100000 declarations
Inspected 1200000 declarations
uncaught exception: Old Wilson proof reachable: ZMod.prod_Ico_one_prime
```

Upstream Alpöge source and `.olean` binary scans confirmed a **4th Mathlib Wilson consumer** not included in `WILSON_SUBSTITUTION.patch`:
- `Formalism/PieriBlockIdeals/PieriColumnMinors/HeightDescentMinors.lean:284` (`theorem wilson_zmod_prod_units`), which called `ZMod.prod_Ico_one_prime l`.

---

## 2. Staged Execution & Verified Closure

1. **Stage 1 — Patch & standalone audit of the 4th consumer (`HeightDescentMinors.lean`):**
   - Replaced `rw [← ZMod.prod_Ico_one_prime l]` with `WilsonMechanism.wilson_from_polygon l Fact.out` in isolated Scout overlay `~/wilson_staged_complete_20261207/`.
   - Strict `--trust=0` compile passed; `HeightDescentAudit.lean` confirmed `#print axioms` on `wilson_zmod_prod_units` and `mu_facts_hold` are strictly `[propext, Classical.choice, Quot.sound]`, recorded direct edge `wilson_zmod_prod_units -> WilsonMechanism.wilson_from_polygon`, and passed across `22,979` reachable declarations with `0` old Wilson dependencies.
2. **Stage 2 — Effective `LEAN_PATH` `.olean` binary exclusion certificate (`olean_exclusion_certificate.json`):**
   - Scanned all **`183,908`** effective `.olean` modules following `LEAN_PATH` shadowing precedence.
   - Non-Mathlib old-Wilson symbol exposures (`wilsons_lemma`, `prime_iff_fac_equiv_neg_one`, `prod_univ_units_id_eq_neg_one`, `prod_Ico_one_prime`): **`0`**.
   - Only `Mathlib/NumberTheory/Wilson.olean` and `Mathlib/FieldTheory/Finite/Basic.olean` retain those symbols in Mathlib, and `0` other Mathlib `.olean` modules contain any reference to them.
   - All `5` `wilson_from_polygon` `.olean` holders match our `WilsonMechanism.olean` + 4 patched consumers.
3. **Stage 3 — Rebuild of `PrincipalHost` / `PrincipalBand` & End-to-End Polygon Proof-Term Audit:**
   - Rebuilt `PrincipalHost.olean` and `PrincipalBand.olean` (`-j1 --trust=0 -DwarningAsError=true`) on the 4-patched overlay: `Dependency audit PASS across 1,478,374 reachable constants`, strictly `[propext, Classical.choice, Quot.sound]`.
   - `StagedWilsonPolygonAudit.lean` (`59,432` inspected declarations in the `11,058`-module `WilsonMechanism` cone out of `186,195`) confirmed **`0` old Wilson calls** and **3 direct calls into `WilsonMechanism.wilson_from_polygon`** reachable from `FVLT.AutomorphicTransfer.mertens_cancellation_from_principal_window`:
     - `Wilson call: GlobalTheory.CocyclePow.exp_low -> WilsonMechanism.wilson_from_polygon`
     - `Wilson call: GlobalTheory.FrobIter.constantCoeff_iterate_invDer_X_sub_mem -> WilsonMechanism.wilson_from_polygon`
     - `Wilson call: Formalism.CohomologicalDescent.HeightDescentMinors.wilson_zmod_prod_units -> WilsonMechanism.wilson_from_polygon`
   - Verified all `9` chain checkpoints from `mertens_cancellation_from_principal_window` → `principal_band_cancellation` → `principal_zero_free` → `principal_window` → `prismaticDieudonneHodge` → `window_matrices` → `isNil_dual_frobenius` → `constantCoeff_pIterate_invariantDerivation_coord` → `constantCoeff_iterate_invDer_X_sub_mem`.

---

## 3. Epistemic Scope Note

- **Established by Lean `--trust=0` overlay:** `principal_band_cancellation` ($V(X) = O_\varepsilon(X^{1/2+\varepsilon})$) and `mertens_cancellation_from_principal_window` ($M(X) = O_\varepsilon(X^{1/2+\varepsilon})$) hold cleanly with standard axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero Mathlib Wilson theorems, and explicit proof-term routing through the Factorial Oracle's polygon Wilson theorem (`WilsonMechanism.wilson_from_polygon`).
- **Remaining open mathematical step (unchanged):** While the Factorial Oracle supplies the local congruence hinge at each prime inside Alpöge's prismatic/Frobenius machinery, the uniform $\sqrt{X}$ bound still enters globally via Alpöge's principal automorphic window (`core_gm`); an independent elementary FVLT proof bypassing the automorphic lift family remains open.

---

## 4. Pinned `.olean` Overlay Inventory (`olean_exclusion_certificate.json`)

| Module | Bytes | SHA-256 | Contains `wilson_from_polygon` | Old Wilson Hits |
|---|---:|---|:---:|---:|
| `WilsonMechanism.olean` | `640,592` | `31f97c531de4e828c90ddd9d9c4c224427bfc44126caf6b002c06b5edda9b1a1` | `True` | `0` |
| `FixedCharacterBand.olean` | `1,437,184` | `73373d1524b8f819618af108a134b85f3f3a972e817e7f2f86127b7bde157944` | `False` | `0` |
| `PrincipalHost.olean` | `89,584` | `52bf65419092f351948f701520998ad4b2469195136ccf3f3831929076719b2f` | `False` | `0` |
| `PrincipalBand.olean` | `94,856` | `3bbfe59fb817bbe5ac2edd5b7e2f365a794b732dbbd39c70f5c3ad1398897a2d` | `False` | `0` |
| `Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffPIterateInvariantDerivationCoord.olean` | `578,784` | `1d4b6247b2871133221a44016f637f5eac9fbc5e3767ef78c79becc652e165d2` | `True` | `0` |
| `Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/LeWeightOfCoeffPow.olean` | `2,479,880` | `2ab92b7ff948e67849aa11b685e7cbdc387a18d8436c359f895349bbc0b81fdf` | `True` | `0` |
| `Development/AbelianVarietyTheory/Proofs/JetHarmonics/FormalGroupCocycleLthPowerCoboundaryModMaximal.olean` | `1,855,960` | `061c37da00cc184556006d188432739a62ed6e9524c77760d3d5a999fa0a23be` | `True` | `0` |
| `Formalism/PieriBlockIdeals/PieriColumnMinors/HeightDescentMinors.olean` | `5,277,040` | `64423e6653d40c1de9a4db5e8f6e44b57ac7aa77dbe2ee3d5be49c466f3e42cf` | `True` | `0` |

---

## 5. Logs & Diff

### `HEIGHT_DESCENT_PATCH.diff`
```diff
--- upstream/Formalism/PieriBlockIdeals/PieriColumnMinors/HeightDescentMinors.lean
+++ variant/Formalism/PieriBlockIdeals/PieriColumnMinors/HeightDescentMinors.lean
@@ -1,4 +1,5 @@
 import Formalism.PieriBlockIdeals.CapelliCentralEnveloping
+import WilsonMechanism
 
 noncomputable section
 
@@ -281,7 +282,12 @@
     Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
 
 theorem wilson_zmod_prod_units : ∏ x ∈ (univ.erase (0 : ZMod l)), x = -1 := by
-  rw [← ZMod.prod_Ico_one_prime l]
+  have hico : Finset.Ico 1 l = Finset.Ico 1 (Nat.succ (l - 1)) :=
+    congrArg (Finset.Ico 1) (Nat.succ_pred_eq_of_pos (Fact.out : l.Prime).pos).symm
+  have hprod : ∏ x ∈ Finset.Ico 1 l, (x : ZMod l) = -1 := by
+    rw [hico, ← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial]
+    exact WilsonMechanism.wilson_from_polygon l Fact.out
+  rw [← hprod]
   symm
   refine Finset.prod_nbij (fun n : ℕ => (n : ZMod l)) ?_ ?_ ?_ (fun _ _ => rfl)
   · intro n hn
```

### `SCOUT_STAGE3_BUILD.log`
```text
=== BUILD PrincipalHost (rc=0) ===

=== BUILD PrincipalBand (rc=0) ===
'FVLT.AutomorphicTransfer.principal_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'FVLT.AutomorphicTransfer.principal_zero_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'FVLT.AutomorphicTransfer.principal_band_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
'FVLT.AutomorphicTransfer.mertens_cancellation_from_principal_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Dependency audit PASS across 1478374 reachable constants
```

### `SCOUT_STAGE3_POLYGON_AUDIT_RUN.log`
```text
HeightDescentMinors in import header: true
Polygon-scoped lookup: 11058 candidate modules of 186195
Inspected 25000 declarations
Inspected 50000 declarations
Wilson call: GlobalTheory.CocyclePow.exp_low -> WilsonMechanism.wilson_from_polygon
Wilson call: GlobalTheory.FrobIter.constantCoeff_iterate_invDer_X_sub_mem -> WilsonMechanism.wilson_from_polygon
Wilson call: Formalism.CohomologicalDescent.HeightDescentMinors.wilson_zmod_prod_units -> WilsonMechanism.wilson_from_polygon
Verified checkpoint: FVLT.AutomorphicTransfer.mertens_cancellation_from_principal_window
Verified checkpoint: FVLT.AutomorphicTransfer.principal_band_cancellation
Verified checkpoint: FVLT.AutomorphicTransfer.principal_zero_free
Verified checkpoint: FVLT.AutomorphicTransfer.principal_window
Verified checkpoint: UpperTheory.Lit.prismaticDieudonneHodge
Verified checkpoint: GlobalTheory.QLog.WindowMat.window_matrices
Verified checkpoint: GlobalTheory.DualFrobNil.isNil_dual_frobenius
Verified checkpoint: GlobalTheory.T.constantCoeff_pIterate_invariantDerivation_coord
Verified checkpoint: GlobalTheory.FrobIter.constantCoeff_iterate_invDer_X_sub_mem
Total direct calls to WilsonMechanism.wilson_from_polygon from FVLT.AutomorphicTransfer.mertens_cancellation_from_principal_window: 3
Staged Wilson polygon proof-term audit PASS (59432 inspected declarations, 0 old Wilson)
```
