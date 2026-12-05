import NonsplitUnitaryHaar
import ScalarNormShell

/-! The nonsplit top orbit measure, with its shell normalization, null chart
exception, and right action inherited from the actual inverse orbit map. -/

open Function Matrix MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace Liu.NonsplitUnitary

open Liu.FloorHaar Liu.NonsplitTrace

set_option linter.overlappingInstances false

section RightAction

variable {K L ι G : Type*} [Field K] [NontriviallyNormedField L] [StarRing L] [Algebra K L]
  [Fintype ι] [DecidableEq ι] [Group G] [MeasurableSpace G] [MeasurableSpace L]

/-- The right orbit action uses the inverse of the group matrix. This follows
from the inverse orbit map, independently of the chosen measurable section. -/
theorem orbitRight_eq_hermitianFibreAction
    {β : K} (Q : (ι → L) → K) (J : Matrix ι ι L)
    (hQ : ∀ x, algebraMap K L (Q x) = hermitianNorm J x)
    {H : Subgroup G} (O : OrbitSection H (HermitianFibre Q β))
    (φ : G →* (Matrix ι ι L)ˣ) (z : ι → L)
    (horbit : ∀ g, (O.orbit g).val = (↑((φ g)⁻¹) : Matrix ι ι L) *ᵥ z)
    (g : G) (hg : (↑(φ g⁻¹) : Matrix ι ι L)ᴴ * J * (↑(φ g⁻¹) : Matrix ι ι L) = J) :
    orbitRight O g = hermitianFibreAction J (↑(φ g⁻¹)) hg Q hQ := by
  funext y
  apply Subtype.ext
  change (O.orbit (O.lift y * g)).val = (↑(φ g⁻¹) : Matrix ι ι L) *ᵥ y.val
  have hy : (↑((φ (O.lift y))⁻¹) : Matrix ι ι L) *ᵥ z = y.val :=
    (horbit _).symm.trans (congrArg Subtype.val (O.right_inverse y))
  rw [horbit, map_mul, _root_.mul_inv_rev, Units.val_mul, ← mulVec_mulVec, hy, map_inv]

end RightAction

section SigmaFinite

variable {K L ι : Type*} [Field K] [NontriviallyNormedField L] [Algebra K L]
  [Fintype ι] [MeasurableSpace K] [MeasurableSpace L] [BorelSpace L] [ProperSpace L]
  [MeasurableMul₂ L]

/-- Normalization by norm-one scalars preserves all compact zero-centred balls.
Their inverse images therefore give a finite-measure exhaustion of the normalized
shell measure, including its scalar mass normalization. -/
theorem sigmaFinite_normalizedHermitianShell (μ : Measure L) [μ.IsAddHaarMeasure]
    [SigmaFinite μ] (Q : (ι → L) → K) (c : K → K)
    (hQ : Measurable Q) (hc : Measurable (fun s => algebraMap K L (c s)))
    (I : Set K) (hunit : ∀ s ∈ I, ‖algebraMap K L (c s)‖ = 1)
    (w : ℝ≥0∞) (hw : w ≠ ⊤) :
    SigmaFinite (w • Measure.map (normalizeHermitian Q c)
      ((Measure.pi fun _ : ι => μ).restrict (Q ⁻¹' I))) := by
  let N := normalizeHermitian Q c
  let P : Measure (ι → L) := Measure.pi fun _ : ι => μ
  let B (n : ℕ) := Metric.closedBall (0 : ι → L) n
  have hm : Measurable N := by
    apply Measurable.of_eval
    intro i
    exact (hc.comp hQ).mul (measurable_pi_apply i)
  refine ⟨⟨⟨B, (fun _ => trivial), ?_, Metric.iUnion_closedBall_nat (0 : ι → L)⟩⟩⟩
  intro n
  have hB : MeasurableSet (B n) := Metric.isClosed_closedBall.measurableSet
  rw [Measure.smul_apply, Measure.map_apply hm hB, Measure.restrict_apply (hm hB)]
  change w * P (N ⁻¹' B n ∩ Q ⁻¹' I) < ⊤
  have hsub : N ⁻¹' B n ∩ Q ⁻¹' I ⊆ B n := by
    intro x hx
    have hnorm : ‖N x‖ = ‖x‖ := by
      unfold N normalizeHermitian
      rw [norm_smul, hunit (Q x) hx.2, one_mul]
    have h := hx.1
    change dist (N x) 0 ≤ (n : ℝ) at h
    change dist x 0 ≤ (n : ℝ)
    simpa only [dist_zero_right, hnorm] using h
  have hfin : P (B n) < ⊤ := (isCompact_closedBall (0 : ι → L) n).measure_lt_top
  exact ENNReal.mul_lt_top hw.lt_top ((measure_mono hsub).trans_lt hfin)

end SigmaFinite

section LocalMeasure

variable {K L ι G : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
  [LocallyCompactSpace K] [NontriviallyNormedField L] [ProperSpace L] [StarRing L] [Algebra K L]
  [Fintype ι] [DecidableEq ι] [Group G] [MeasurableSpace G]
  [MeasurableSpace K] [BorelSpace K] [MeasurableSpace L] [BorelSpace L]
  [MeasurableAdd₂ L] [MeasurableMul₂ L]

/-- At a nonzero value, choose one fixed-field normalization shell and
construct the invariant, sigma-finite measure on Liu's nonsplit norm fibre.
The normalization data and its ambient pushforward stay explicit so that
the trace-chart comparison can use this exact measure. -/
theorem exists_nonsplitOrbitGauge
    (μK : Measure K) [μK.IsAddHaarMeasure]
    (μL : Measure L) [μL.IsAddHaarMeasure] [Regular μL] [SigmaFinite μL]
    (J : Matrix ι ι L) (hJ : J.det ≠ 0) (hstar : Continuous (star : L → L))
    (Q : (ι → L) → K) (hQ : ∀ x, algebraMap K L (Q x) = hermitianNorm J x)
    (hQmeas : Measurable Q)
    (hfixed : ∀ a : K, star (algebraMap K L a) = algebraMap K L a)
    (hAlg : Isometry (algebraMap K L)) {β : K} (hβ : β ≠ 0)
    {H : Subgroup G} (O : OrbitSection H (HermitianFibre Q β))
    (φ : G →* (Matrix ι ι L)ˣ)
    (hunitary : ∀ g, (↑(φ g) : Matrix ι ι L)ᴴ * J * (↑(φ g) : Matrix ι ι L) = J)
    (z : ι → L) (horbit : ∀ g, (O.orbit g).val = (↑((φ g)⁻¹) : Matrix ι ι L) *ᵥ z) :
    ∃ (I : Set K) (c : K → K) (ν : Measure (HermitianFibre Q β)),
      IsCompact I ∧ IsOpen I ∧ β ∈ I ∧ μK I ≠ 0 ∧ μK I ≠ ⊤ ∧ Measurable c ∧
      (∀ s ∈ I, s ≠ 0 ∧ c s ≠ 0 ∧ c s ^ 2 * s = β ∧ ‖c s‖ = 1) ∧
      Measure.map Subtype.val ν = (μK I)⁻¹ • Measure.map (normalizeHermitian Q c)
        ((Measure.pi fun _ : ι => μL).restrict (Q ⁻¹' I)) ∧
      SigmaFinite ν ∧ (∀ i : ι, ν {x | x.val i = 0} = 0) ∧
      (∀ g, MeasurePreserving (orbitRight O g) ν ν) := by
  obtain ⟨I, c, hcompact, hopen, hmem, hIpos, hIfin, hc, hshell⟩ :=
    exists_measurable_unit_scale μK β hβ
  have hI : MeasurableSet I := hopen.measurableSet
  have hcs (s : K) (hs : s ∈ I) : c s ^ 2 * s = β := (hshell s hs).2.2.1
  have hcm : Measurable (fun s => algebraMap K L (c s)) := hAlg.continuous.measurable.comp hc
  have hcu (s : K) (hs : s ∈ I) : ‖algebraMap K L (c s)‖ = 1 := by
    have hdist := hAlg.dist_eq (c s) 0
    simp only [map_zero, dist_zero_right] at hdist
    exact hdist.trans (hshell s hs).2.2.2
  let P : Measure (ι → L) := Measure.pi fun _ : ι => μL
  let base := O.orbit 1
  let N := normalizeHermitianToFibre J Q c I base hQ hfixed hcs
  let ν₀ := Measure.map N (P.restrict (Q ⁻¹' I))
  let ν := (μK I)⁻¹ • ν₀
  have hmap : Measure.map Subtype.val ν =
      (μK I)⁻¹ • Measure.map (normalizeHermitian Q c) (P.restrict (Q ⁻¹' I)) := by
    change Measure.map Subtype.val ((μK I)⁻¹ • ν₀) = _
    rw [Measure.map_smul _ measurable_subtype_coe.aemeasurable]
    rw [show ν₀ = Measure.map N (P.restrict (Q ⁻¹' I)) from rfl,
      show N = normalizeHermitianToFibre J Q c I base hQ hfixed hcs from rfl,
      map_normalizedHermitianFibre_ambient P J Q c hQ hfixed I hI base hcs hQmeas hcm]
  refine ⟨I, c, ν, hcompact, hopen, hmem, hIpos, hIfin, hc, hshell, hmap, ?_, ?_, ?_⟩
  · apply SigmaFinite.of_map ν measurable_subtype_coe.aemeasurable
    rw [hmap]
    exact sigmaFinite_normalizedHermitianShell μL Q c hQmeas hcm I hcu _
      (ENNReal.inv_ne_top.mpr hIpos)
  · intro i
    have hnull : ν₀ {x | x.val i = 0} = 0 :=
      normalizedHermitianFibre_coordinate_null μL J Q c hQ hfixed I hI hβ base hcs hQmeas hcm i
    rw [show ν = (μK I)⁻¹ • ν₀ from rfl, Measure.smul_apply, hnull, smul_zero]
  · intro g
    rw [orbitRight_eq_hermitianFibreAction Q J hQ O φ z horbit g (hunitary g⁻¹)]
    have hmp : MeasurePreserving (hermitianFibreAction J (↑(φ g⁻¹)) (hunitary g⁻¹) Q hQ)
        ν₀ ν₀ :=
      measurePreserving_normalizedHermitianFibre μL J _ hJ (hunitary g⁻¹) hstar
        Q c hQ hfixed I hI base hcs hQmeas hcm
    refine ⟨hmp.measurable, ?_⟩
    change Measure.map _ ((μK I)⁻¹ • ν₀) = (μK I)⁻¹ • ν₀
    rw [Measure.map_smul _ hmp.measurable.aemeasurable, hmp.map_eq]

end LocalMeasure

#print axioms orbitRight_eq_hermitianFibreAction
#print axioms sigmaFinite_normalizedHermitianShell
#print axioms exists_nonsplitOrbitGauge

end Liu.NonsplitUnitary
