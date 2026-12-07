import StaircaseQRTransport
import StaircaseAngular

/-! The staircase QR moment on the actual independent Gaussian samples. -/

open MeasureTheory
open RelativeFock.StaircaseQR

noncomputable section

namespace RelativeFock

/-- Every positive staircase rank has the exact normalized Mellin moment
under the standard independent complex Gaussian at the infinite places. -/
theorem staircase_gaussian_mellin (f n B Δ : ℕ) (hΔ : 0 < Δ) :
    ArchimedeanMellinBridge B Δ (gaussianConfig f (n + 1))
      (staircaseAtPlaces B Δ) logRadius := by
  apply archimedeanMellinBridge_staircase_qr B Δ hΔ
    (gaussianConfig f (n + 1)) (haarAngularLaw f n) angle triangular logRadius
    (angle_measurable _ _) (expRadius_measurable _ _)
    (staircaseWeight_measurable B Δ) (staircaseWeight_integrable B Δ)
    (staircaseWeight_integral_pos B Δ)
  · exact joint_law f (n + 1)
  · filter_upwards [positive_qr_ae f (n + 1)] with Z hZ
    intro v
    exact ⟨(hZ v).1.symm, (hZ v).2.1⟩
  · filter_upwards [expRadius_eq_squared_diagonal_ae f (n + 1)] with Z hZ
    intro u v
    exact hZ (u, v)

end RelativeFock

#print axioms RelativeFock.staircase_gaussian_mellin
