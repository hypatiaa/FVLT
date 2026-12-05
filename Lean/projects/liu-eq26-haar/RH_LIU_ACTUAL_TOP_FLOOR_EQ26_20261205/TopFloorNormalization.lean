import NormalizedStabilizerHaar
import Eq26TopOrbitAssembly

/-! Compare the constructed top floor with Liu's convolution using the
mass-one right Haar on the integral stabilizer and the original conull section. -/

open Set MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ENNReal Pointwise

namespace Liu.Eq26TopFloor

open Liu.FloorHaar

section Stabilizer

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  [MeasurableInv H] [MeasurableMul H]

/-- Liu's mass-one terminal right Haar is uniquely the constructed right Haar.
Inversion permits the use of left Haar uniqueness without unimodularity. -/
theorem original_stabilizerHaar_eq (A : PositiveCompacts H) (hA : (A : Set H)⁻¹ = (A : Set H))
    (θ : Measure H) [SigmaFinite θ] [θ.IsMulRightInvariant] (hθ : θ A = 1) :
    θ = normalizedStabilizerRight A := by
  have hh : θ.inv A = 1 := by rw [Measure.inv_apply, hA, hθ]
  have hinv : haarMeasure A = θ.inv := (haarMeasure_eq_iff A θ.inv).mpr hh
  have h := congrArg Measure.inv hinv
  simpa only [normalizedStabilizerRight, Measure.inv_inv] using h.symm

end Stabilizer

section Floor

variable {G Y : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [MeasurableSpace Y] {H : Subgroup G}

/-- Liu uses the original chart only on its conull measurable domain.
Extending the section on the complement does not change the convolution. -/
theorem floorMeasure_eq_chartConvolution (O : OrbitSection H Y)
    (ρ : Measure H) [SFinite ρ] [ρ.IsMulRightInvariant] (ν : Measure Y) [SFinite ν]
    (good : Set Y) (hgood : MeasurableSet good) (hnull : ν goodᶜ = 0)
    (s : Y → G) (hs : Measurable s) (hsection : ∀ y ∈ good, O.orbit (s y) = y) :
    floorMeasure O ρ ν =
      Measure.map (fun p : H × Y => (p.1 : G) * s p.2) (ρ.prod (ν.restrict good)) := by
  classical
  let extend (y : Y) := if y ∈ good then s y else O.lift y
  have hmeas : Measurable extend := hs.ite hgood O.lift_measurable
  let O' : OrbitSection H Y :=
    { O with
      lift := extend
      lift_measurable := hmeas
      right_inverse := by
        intro y
        by_cases hy : y ∈ good
        · simpa only [extend, ite_eq_left hy] using hsection y hy
        · simpa only [extend, ite_eq_right hy] using O.right_inverse y }
  have hre : ν.restrict good = ν := by
    apply Measure.restrict_eq_self_of_ae_mem
    exact ae_iff.mpr hnull
  rw [floorMeasure_section_independent O O' rfl ρ ν, hre]
  unfold floorMeasure
  apply Measure.map_congr
  have hprod : ∀ᵐ p : H × Y ∂ρ.prod ν, p.2 ∈ good := by
    apply ae_iff.mpr
    rw [show {p : H × Y | ¬p.2 ∈ good} = (univ : Set H) ×ˢ goodᶜ by ext p; simp,
      Measure.prod_prod, hnull, mul_zero]
  filter_upwards [hprod] with p hp
  change (p.1 : G) * extend p.2 = (p.1 : G) * s p.2
  simp only [extend, ite_eq_left hp]

variable [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
  [BorelSpace H] [MeasurableInv H] [MeasurableMul H]

/-- The original convolution uses the same right Haar and has exactly the
constructed orbit measure as its quotient with a mass-one stabilizer tube. -/
theorem liu_topFloor_matches_original (O : OrbitSection H Y)
    (ν : Measure Y) [SFinite ν] (hν : ∀ g, MeasurePreserving (orbitRight O g) ν ν)
    (A : PositiveCompacts H) (hA : (A : Set H)⁻¹ = (A : Set H))
    (θ : Measure H) [SigmaFinite θ] [θ.IsMulRightInvariant] (hθ : θ A = 1)
    (good : Set Y) (hgood : MeasurableSet good) (hnull : ν goodᶜ = 0)
    (s : Y → G) (hs : Measurable s) (hsection : ∀ y ∈ good, O.orbit (s y) = y) :
    let original := Measure.map (fun p : H × Y => (p.1 : G) * s p.2) (θ.prod (ν.restrict good))
    θ = normalizedStabilizerRight A ∧
    original = floorMeasure O (normalizedStabilizerRight A) ν ∧
    original.IsMulRightInvariant ∧
    Measure.map O.orbit (original.restrict
      ((orbitCoordinates O) '' ((A : Set H) ×ˢ (univ : Set Y)))) = ν := by
  dsimp only
  have h := original_stabilizerHaar_eq A hA θ hθ
  have hc := (floorMeasure_eq_chartConvolution O θ ν good hgood hnull s hs hsection).symm
  refine ⟨h, hc.trans (congrArg (fun ρ => floorMeasure O ρ ν) h), ?_, ?_⟩
  · rw [hc]
    exact floorMeasure_right_invariant O θ ν hν
  · rw [hc]
    exact floor_quotient_recovery O θ ν A hθ

end Floor

#print axioms original_stabilizerHaar_eq
#print axioms floorMeasure_eq_chartConvolution
#print axioms liu_topFloor_matches_original

end Liu.Eq26TopFloor
