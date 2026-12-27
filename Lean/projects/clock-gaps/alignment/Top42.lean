import Cost42
open Finset ZMod
noncomputable section
namespace Phase42
variable {L : ℕ} [NeZero L]

def twist (s : Finset ℕ) (g : ℕ) (f : ℕ → ℂ) (k : ZMod L) :=
  ∑ u ∈ s, f u * stdAddChar (k * (↑(g*u) : ZMod L))

theorem budget (s : Finset ℕ) (g t : ℕ) (hh : g*t < L) (f : ℕ → ℂ)
    (M : ℝ) (hm : 0 ≤ M) (bound : ∀ k : ZMod L, ‖twist s g f k‖ ≤ M) :
    ‖∑ u ∈ s with g*u/L = g*(u+t)/L, f u‖ ≤ (2 + Real.log L)*M := by
  rw [expansion s g t hh, mul_sum]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (total (L:=L) (g*t)) hm)
  rw [sum_mul]
  apply sum_le_sum
  intro k _
  rw [norm_mul, norm_inv, Complex.norm_natCast, norm_mul, ← mul_assoc,
    mul_comm ((L:ℝ)⁻¹), ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (bound k) (by positivity)

theorem halfChar (m : ℕ) (e : L = 2*m) (k : ZMod L) :
    stdAddChar (k * (m : ZMod L)) = (-1 : ℂ)^k.val := by
  have z := stdAddChar_coe (N:=L) (m : ℤ)
  rw [Int.cast_natCast, Int.cast_natCast] at z
  have eql : (L:ℂ) = 2*m := by exact_mod_cast e
  have hn : (L:ℂ) ≠ 0 := NeZero.ne _
  rw [show 2 * (Real.pi:ℂ) * Complex.I * m / L = Real.pi * Complex.I by
        apply (div_eq_iff hn).mpr; rw [eql]; ring, Complex.exp_pi_mul_I] at z
  rw [← z, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, natCast_zmod_val]

theorem flip (s : Finset ℕ) (g : ℕ) (f : ℕ → ℂ) (W : ZMod L → ℂ) (d : ZMod L) :
    (∑ u ∈ s, f u * W (↑(g*u) + d)) =
    (L:ℂ)⁻¹ * ∑ k : ZMod L, dft W k * twist s g f k * stdAddChar (k*d) := by
  unfold twist
  simp_rw [mul_sum, sum_mul, mul_sum]
  rw [sum_comm (s := univ) (t := s)]
  apply sum_congr rfl
  intro u _
  have h := congrFun (dft.symm_apply_apply W) ((↑(g*u) : ZMod L)+d)
  rw [invDFT_apply, smul_eq_mul] at h
  rw [← h, mul_sum, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [smul_eq_mul, mul_add, AddChar.map_add_eq_mul]
  ring

theorem top (s : Finset ℕ) (g : ℕ) (f : ℕ → ℂ) (W : ZMod L → ℂ)
    (m : ℕ) (e : L = 2*m) :
    (∑ u ∈ s, f u * W (↑(g*u))) - (∑ u ∈ s, f u * W (↑(g*u) + m)) =
    2 * ((L:ℂ)⁻¹ * ∑ k : ZMod L with Odd k.val, dft W k * twist s g f k) := by
  have z := flip s g f W 0
  simp only [add_zero, mul_zero, AddChar.map_zero_eq_one, mul_one] at z
  rw [z, flip, ← mul_sub, mul_left_comm (2:ℂ), sum_filter, mul_sum, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [halfChar m e k]
  by_cases h : Odd k.val
  · rw [ite_eq_left h, h.neg_one_pow]; ring
  · have he : Even k.val := not_not.mp (mt Nat.not_even_iff_odd.mp h)
    rw [ite_eq_right h, he.neg_one_pow]; ring
#print axioms top
#print axioms budget
end Phase42
