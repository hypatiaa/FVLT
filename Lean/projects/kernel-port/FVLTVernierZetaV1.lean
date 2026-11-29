import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Tactic

/-! FVLT Definitions 3.4/3.5 and the algebraic part of Remark 3.6, N >= 2. -/
namespace FVLT.VernierZetaV1
noncomputable section

def ratio (N : ℕ) : ℝ := ((N:ℝ)+1)/((N:ℝ)-1)
def zeta (N : ℕ) : ℝ := Real.artanh ((N:ℝ)⁻¹)

structure Shell where
  value : ℕ
  two_le : 2 ≤ value

theorem shell_gt_one (N : ℕ) (hN : 2≤N) : 1 < (N:ℝ) := by exact_mod_cast hN

theorem reciprocal_domain (N : ℕ) (hN : 2≤N) : (N:ℝ)⁻¹ ∈ Set.Ioo (0:ℝ) 1 := by
  have h := shell_gt_one N hN
  constructor
  · positivity
  · exact (inv_lt_one₀ (by linarith)).mpr h

theorem ratio_pos (N : ℕ) (hN : 2≤N) : 0 < ratio N := by
  have h := shell_gt_one N hN
  unfold ratio
  apply div_pos <;> linarith

theorem mobius_ratio (N : ℕ) (hN : 2≤N) :
    (1+(N:ℝ)⁻¹)/(1-(N:ℝ)⁻¹) = ratio N := by
  have h := shell_gt_one N hN
  have hn : (N:ℝ) ≠ 0 := by linarith
  have hd : (N:ℝ)-1 ≠ 0 := by linarith
  have hi : 1-(N:ℝ)⁻¹ ≠ 0 := by have := reciprocal_domain N hN; linarith [this.2]
  unfold ratio
  field_simp

theorem zeta_half_log (N : ℕ) (hN : 2≤N) :
    zeta N = (1/2:ℝ)*Real.log (ratio N) := by
  have hx := reciprocal_domain N hN
  rw [zeta,Real.artanh_eq_half_log ⟨by linarith [hx.1],le_of_lt hx.2⟩,mobius_ratio N hN]

theorem exp_two_zeta (N : ℕ) (hN : 2≤N) : Real.exp (2*zeta N) = ratio N := by
  rw [zeta_half_log N hN]
  have he : (2:ℝ)*((1/2:ℝ)*Real.log (ratio N)) = Real.log (ratio N) := by ring
  rw [he,Real.exp_log (ratio_pos N hN)]

theorem tanh_zeta (N : ℕ) (hN : 2≤N) : Real.tanh (zeta N) = (N:ℝ)⁻¹ := by
  have hx := reciprocal_domain N hN
  exact Real.tanh_artanh ⟨by linarith [hx.1],hx.2⟩

theorem zeta_pos (N : ℕ) (hN : 2≤N) : 0 < zeta N :=
  Real.artanh_pos (reciprocal_domain N hN)

theorem ratio_excess (N : ℕ) (hN : 2≤N) : ratio N = 1+2/((N:ℝ)-1) := by
  have h := shell_gt_one N hN
  unfold ratio
  field_simp
  ring

theorem ratio_gt_one (N : ℕ) (hN : 2≤N) : 1 < ratio N := by
  rw [ratio_excess N hN]
  have h := shell_gt_one N hN
  have hp : 0 < (2:ℝ)/((N:ℝ)-1) := div_pos (by norm_num) (by linarith)
  linarith

end
end FVLT.VernierZetaV1
