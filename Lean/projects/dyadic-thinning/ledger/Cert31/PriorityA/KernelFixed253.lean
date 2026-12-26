import CubicSupport
open MeasureTheory Filter Topology
noncomputable section
def kerFixed253 (t : ℝ) : ℝ :=
  if t = Real.pi / 120 ∨ t = -(Real.pi / 120) then 30 / Real.pi else ker253 t
@[simp] theorem kerFixed_pos253 : kerFixed253 (Real.pi / 120) = 30 / Real.pi := by simp [kerFixed253]
@[simp] theorem kerFixed_neg253 : kerFixed253 (-(Real.pi / 120)) = 30 / Real.pi := by simp [kerFixed253]
theorem kerFixed_ae253 (Y : ℝ) :
    ∀ᵐ u : ℝ, kerFixed253 (Y-u) = ker253 (Y-u) := by
  filter_upwards [show ∀ᵐ u : ℝ, u ≠ Y - Real.pi / 120 from by simp [ae_iff],
    show ∀ᵐ u : ℝ, u ≠ Y + Real.pi / 120 from by simp [ae_iff]] with u h g
  unfold kerFixed253
  exact ite_eq_right (by rintro (e|e); exact h (by linarith); exact g (by linarith))
theorem convFixed253 (Y : ℝ) :
    (∫ u : ℝ, (kerFixed253 (Y-u) : ℂ) * band253 u) = conv253 Y := by
  apply integral_congr_ae
  filter_upwards [kerFixed_ae253 Y] with u hu
  simp only [hu]
#print axioms convFixed253
