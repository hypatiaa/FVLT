import OneProduct
namespace DoubleTone

noncomputable def symbol (R A B u : ℂ) := (R-1)^2 + (A+B-2*R) + u*(B-A)

theorem combine (R A B u v : ℂ) :
    (R-1)^2 + ((v-1)*R-(u-1)*A) + ((u+1)*B-(v+1)*R) =
      symbol R A B u := by unfold symbol; ring

theorem survives (R A B u : ℂ)
    (hR : ‖R‖ ≤ 2) (hA : ‖A‖ ≤ 2) (hB : ‖B‖ ≤ 2)
    (hu : 200 ≤ ‖u‖) (hg : 1/10 ≤ ‖B-A‖) :
    3 ≤ ‖symbol R A B u‖ := by
  have hr : ‖R-1‖ ≤ 3 := by
    have h := norm_sub_le R (1 : ℂ)
    rw [norm_one] at h
    linarith
  have h1 : ‖(R-1)^2‖ ≤ 9 := by
    rw [norm_pow]
    nlinarith [norm_nonneg (R-1)]
  have h2 : ‖A+B-2*R‖ ≤ 8 := by
    have h := norm_sub_le (A+B) (2*R)
    rw [norm_mul, Complex.norm_ofNat] at h
    linarith [norm_add_le A B]
  have h3 : 20 ≤ ‖u*(B-A)‖ := by
    rw [norm_mul]
    nlinarith
  let z := (R-1)^2 + (A+B-2*R)
  have hz : ‖z‖ ≤ 17 := by
    unfold z
    linarith [norm_add_le ((R-1)^2) (A+B-2*R)]
  have he : symbol R A B u - z = u*(B-A) := by unfold symbol z; ring
  have h := norm_sub_le (symbol R A B u) z
  rw [he] at h
  linarith

theorem mixed (x e : ℂ) :
    ‖(x+e)^2-x^2‖ ≤ 2*‖x‖*‖e‖ + ‖e‖^2 := by
  rw [show (x+e)^2-x^2 = 2*x*e+e^2 by ring]
  have h := norm_add_le (2*x*e) (e^2)
  rw [norm_pow, norm_mul, norm_mul, Complex.norm_ofNat] at h
  exact h

theorem uniqueTop (a b t : ℝ) (ha : a ≤ t) (hb : b ≤ t)
    (he : a+b=2*t) : a=t ∧ b=t := by constructor <;> linarith
end DoubleTone
#print axioms DoubleTone.combine
#print axioms DoubleTone.survives
#print axioms DoubleTone.mixed
#print axioms DoubleTone.uniqueTop
