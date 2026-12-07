import BartlettMellinBridge
import QRLeadingMinor

/-! Feed the exact staircase factorization into the Bartlett Mellin theorem. -/

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace RelativeFock

variable {f n : ℕ}

def staircaseAtPlaces (B Δ : ℕ) (Z : FockConfig f (n + 1)) : ℂ :=
  ∏ v, HookRH.Archimedean.staircasePoly (Z v) B (Δ - 1)

def qrMatrixProduct (Q R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Q * R

/-- On the joint unweighted QR law, the concrete product of staircase
polynomials satisfies the Mellin bridge. The QR decomposition, constraint
on its diagonal, and law are all about the same matrix samples. -/
theorem archimedeanMellinBridge_staircase_qr (B Δ : ℕ) (hΔ : 0 < Δ)
    (μ ν : Measure (FockConfig f (n + 1))) [SFinite ν]
    (Q R : FockConfig f (n + 1) → FockConfig f (n + 1))
    (logRadius : FockConfig f (n + 1) → Fin (n + 1) → Fin f → ℝ)
    (hQ : Measurable Q) (hr : Measurable (expRadius logRadius))
    (hWm : Measurable (fun A : FockConfig f (n + 1) ↦ ‖staircaseAtPlaces B Δ A‖ ^ 2))
    (hWI : Integrable (fun A ↦ ‖staircaseAtPlaces B Δ A‖ ^ 2) ν)
    (hWpos : 0 < ∫ A, ‖staircaseAtPlaces B Δ A‖ ^ 2 ∂ν)
    (hLaw : Measure.map (fun Z ↦ (Q Z, expRadius logRadius Z)) μ =
      ν.prod (bartlettLaw f (n + 1)))
    (hQR : ∀ᵐ Z ∂μ, ∀ v,
      Z v = qrMatrixProduct (Q Z v) (R Z v) ∧
        Matrix.IsUpperTriangular (R Z v))
    (hDiag : ∀ᵐ Z ∂μ, ∀ u v, expRadius logRadius Z (u, v) = ‖R Z v u.rev u.rev‖ ^ 2) :
    ArchimedeanMellinBridge B Δ μ (staircaseAtPlaces B Δ) logRadius := by
  apply archimedeanMellinBridge_of_bartlett B Δ μ _ logRadius ν Q
    (fun A ↦ ‖staircaseAtPlaces B Δ A‖ ^ 2) hQ hr hWm hWI hWpos hLaw
  filter_upwards [hQR, hDiag] with Z hz hd
  unfold staircaseAtPlaces
  simp only [norm_prod, ← Finset.prod_pow]
  have hlocal (v : Fin f) :
      ‖HookRH.Archimedean.staircasePoly (Z v) B (Δ - 1)‖ ^ 2 =
        ‖HookRH.Archimedean.staircasePoly (Q Z v) B (Δ - 1)‖ ^ 2 *
          ∏ u : Fin (n + 1), expRadius logRadius Z (u, v) ^ diagonalWeight B Δ (u, v) := by
    calc
      _ = ‖HookRH.Archimedean.staircasePoly (qrMatrixProduct (Q Z v) (R Z v)) B (Δ - 1)‖ ^ 2 :=
        congrArg (fun M ↦ ‖HookRH.Archimedean.staircasePoly M B (Δ - 1)‖ ^ 2) (hz v).1
      _ = ‖HookRH.Archimedean.staircasePoly (Q Z v) B (Δ - 1)‖ ^ 2 *
          ∏ u : Fin (n + 1), (‖R Z v u.rev u.rev‖ ^ 2) ^ (B + u.val * (Δ - 1)) :=
        HookRH.Archimedean.staircasePoly_normSq_mul_upperTriangular
          (Q Z v) (R Z v) B (Δ - 1) (hz v).2
      _ = _ := by
        congr 1
        refine Finset.prod_congr rfl (fun u _ ↦ ?_)
        rw [hd, ← Real.rpow_natCast]
        congr 1
        unfold diagonalWeight
        push_cast [Nat.cast_sub (Nat.succ_le_of_lt hΔ)]
        ring
  simp_rw [hlocal]
  rw [Finset.prod_mul_distrib, ← Finset.univ_product_univ, Finset.prod_product]
  congr 1
  exact Finset.prod_comm

end RelativeFock

#print axioms RelativeFock.archimedeanMellinBridge_staircase_qr
