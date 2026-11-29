import Mathlib

open MeasureTheory Set
open scoped BigOperators

namespace AtlasLog.ShiftGrid

/-- Number of hits along a translate of the integer grid in a window of n unit tiles. -/
noncomputable def gridCount (E : Set ℝ) (a : ℝ) (n : ℕ) (u : ℝ) : ℕ := by
  classical
  exact ((Finset.range n).filter (fun (k : ℕ) => u + (a + (k : ℝ)) ∈ E)).card

/-- The average count over one unit of translation is the Lebesgue measure of E. -/
theorem measure_eq_integral_gridCount (E : Set ℝ) (a : ℝ) (n : ℕ) (hm : MeasurableSet E)
    (hs : E ⊆ Ioc a (a + n)) :
    volume.real E = ∫ u in (0 : ℝ)..1, (gridCount E a n u : ℝ) := by
  classical
  let F := E.indicator (fun _ => (1 : ℝ))
  let edge (k : ℕ) := a + (k : ℝ)
  have hF (b c : ℝ) : IntervalIntegrable F volume b c := by
    apply intervalIntegrable_iff.2
    exact ((intervalIntegrable_const (a := b) (b := c) (μ := volume) (c := (1 : ℝ))).def').indicator hm
  have hshift (k : ℕ) : IntervalIntegrable (fun u => F (u + edge k)) volume 0 1 := by
    simpa using (hF (0 + edge k) (1 + edge k)).comp_add_right (edge k)
  have htile (k : ℕ) : (∫ t in edge k..edge (k+1), F t) =
      ∫ u in (0:ℝ)..1, F (u + edge k) := by
    rw [intervalIntegral.integral_comp_add_right, zero_add]
    have he : edge (k+1) = 1 + edge k := by simp [edge, Nat.cast_add]; ring
    rw [he]
  calc
    volume.real E = ∫ t in edge 0..edge n, F t := by
      have ha : a ≤ a + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
      simp only [edge, Nat.cast_zero, add_zero]
      rw [intervalIntegral.integral_of_le ha]
      change volume.real E = ∫ t in Ioc a (a + n), E.indicator (fun _ => (1:ℝ)) t
      rw [setIntegral_indicator hm, inter_eq_right.mpr hs, setIntegral_const]
      simp
    _ = ∑ k ∈ Finset.range n, ∫ t in edge k..edge (k+1), F t :=
      (intervalIntegral.sum_integral_adjacent_intervals (a := edge) (fun k _ => hF _ _)).symm
    _ = ∑ k ∈ Finset.range n, ∫ u in (0:ℝ)..1, F (u + edge k) := by simp_rw [htile]
    _ = ∫ u in (0:ℝ)..1, ∑ k ∈ Finset.range n, F (u + edge k) :=
      (intervalIntegral.integral_finsetSum (fun k _ => hshift k)).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro u _
      change (∑ k ∈ Finset.range n, E.indicator (fun _ => (1:ℝ)) (u + (a+k))) = _
      simp only [Set.indicator_apply, Finset.sum_boole]
      rfl

/-- A uniform certificate for the shifted finite grid gives the continuous tail bound. -/
theorem measure_le_of_shift_counts (E : Set ℝ) (a : ℝ) (n : ℕ) (B : ℝ)
    (hm : MeasurableSet E) (hs : E ⊆ Ioc a (a + n))
    (hc : ∀ u ∈ Ioc (0 : ℝ) 1, (gridCount E a n u : ℝ) ≤ B) :
    volume.real E ≤ B := by
  rw [measure_eq_integral_gridCount E a n hm hs,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  calc
    _ ≤ ∫ _ in Ioc (0:ℝ) 1, B := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ (fun _ => Nat.cast_nonneg _)
      · exact integrableOn_const measure_Ioc_lt_top.ne
      · exact (ae_restrict_mem measurableSet_Ioc).mono hc
    _ = B := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
      simp

end AtlasLog.ShiftGrid
