import NearOneRoot
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! A compact norm-value shell and measurable fixed-field scalars for the
nonsplit top fibre. Reuse Liu's near-one root branch on (d - 1)/4, including
dyadic fields. -/

open MeasureTheory Set
open scoped ENNReal

namespace Liu.NonsplitTrace

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
  [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Near any nonzero terminal norm β, the scalar c(s) taken in the fixed
field is a unit and sends norm s to β by quadratic scaling. The shell has
positive finite mass for the original additive Haar. -/
theorem exists_measurable_unit_scale (μ : Measure K) [μ.IsAddHaarMeasure] (β : K) (hβ : β ≠ 0) :
    ∃ (I : Set K) (c : K → K), IsCompact I ∧ IsOpen I ∧ β ∈ I ∧
      μ I ≠ 0 ∧ μ I ≠ ⊤ ∧ Measurable c ∧
      (∀ s ∈ I, s ≠ 0 ∧ c s ≠ 0 ∧ c s ^ 2 * s = β ∧ ‖c s‖ = 1) := by
  classical
  have hβn : 0 < ‖β‖ := norm_pos_iff.mpr hβ
  have h4 : (4 : K) ≠ 0 := by norm_num
  have h4n : 0 < ‖(4 : K)‖ := norm_pos_iff.mpr h4
  obtain ⟨r, hr, hRc⟩ := Metric.exists_isCompact_closedBall β
  let ρ := min r ((min ‖β‖ (‖β‖ * ‖(4 : K)‖)) / 2)
  have hlim : 0 < min ‖β‖ (‖β‖ * ‖(4 : K)‖) :=
    lt_min hβn (mul_pos hβn h4n)
  have hρ : 0 < ρ := lt_min hr (half_pos hlim)
  have hρr : ρ ≤ r := min_le_left _ _
  have hρβ : ρ < ‖β‖ :=
    ((min_le_right _ _).trans_lt (half_lt_self hlim)).trans_le (min_le_left _ _)
  have hρ4 : ρ < ‖β‖ * ‖(4 : K)‖ :=
    ((min_le_right _ _).trans_lt (half_lt_self hlim)).trans_le (min_le_right _ _)
  let I := Metric.closedBall β ρ
  have hIo : IsOpen I := IsUltrametricDist.isOpen_closedBall β hρ.ne'
  have hIc : IsCompact I := hRc.of_isClosed_subset Metric.isClosed_closedBall
    (Metric.closedBall_subset_closedBall hρr)
  have hIβ : β ∈ I := Metric.mem_closedBall_self hρ.le
  have hinputs (s : K) (hs : s ∈ I) : s ≠ 0 ∧ ‖(β / s - 1) / 4‖ < 1 := by
    have hsb : ‖s - β‖ ≤ ρ := by simpa [I, Metric.mem_closedBall, dist_eq_norm] using hs
    have hsn : ‖s‖ = ‖β‖ := by
      rw [← sub_add_cancel s β,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (hsb.trans_lt hρβ).ne,
        max_eq_right (hsb.trans hρβ.le)]
    have hs0 : s ≠ 0 := norm_pos_iff.mp (hsn.symm ▸ hβn)
    refine ⟨hs0, ?_⟩
    rw [show β / s - 1 = (β - s) / s by rw [sub_div, div_self hs0],
      norm_div, norm_div, norm_sub_rev β s, hsn, div_lt_iff₀ h4n, one_mul,
      div_lt_iff₀ hβn, mul_comm]
    exact hsb.trans_lt hρ4
  let d (s : I) : Liu.NearOneRoot.Domain K := ⟨β / (s : K), (hinputs _ s.property).2⟩
  have hd : Continuous d :=
    (continuous_const.div continuous_subtype_val (fun s => (hinputs _ s.property).1)).subtype_mk _
  let C : I → K := Liu.NearOneRoot.root ∘ d
  have hC : Continuous C := Liu.NearOneRoot.continuous_root.comp hd
  let c (s : K) : K := if hs : s ∈ I then C ⟨s, hs⟩ else 1
  have hc : Measurable c := hC.measurable.dite measurable_const hIo.measurableSet
  refine ⟨I, c, hIc, hIo, hIβ, hIo.measure_ne_zero μ ⟨β, hIβ⟩, hIc.measure_ne_top, hc, ?_⟩
  intro s hs
  have hs0 := (hinputs _ hs).1
  have hc' : c s = Liu.NearOneRoot.root (d ⟨s, hs⟩) := by simp [c, C, hs]
  have hcn : ‖c s‖ = 1 := hc' ▸ Liu.NearOneRoot.norm_root (d ⟨s, hs⟩)
  have hc0 : c s ≠ 0 := norm_pos_iff.mp (hcn.symm ▸ zero_lt_one)
  refine ⟨hs0, hc0, ?_, hcn⟩
  rw [hc', Liu.NearOneRoot.root_sq]
  exact div_mul_cancel₀ β hs0

#print axioms exists_measurable_unit_scale

end Liu.NonsplitTrace
