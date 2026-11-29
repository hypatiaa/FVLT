import FVLTVernierZetaV1

/-! Exact order properties and the named 720 worked instance; no metric interpretation. -/
namespace FVLT.VernierOrderV1
open VernierZetaV1
noncomputable section

theorem ratio_strict_decrease (N M : ℕ) (hN : 2≤N) (hNM : N<M) : ratio M < ratio N := by
  have hn := shell_gt_one N hN
  have hnm : (N:ℝ)<M := by exact_mod_cast hNM
  unfold ratio
  apply (div_lt_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

theorem zeta_strict_decrease (N M : ℕ) (hN : 2≤N) (hNM : N<M) : zeta M < zeta N := by
  have hM : 2≤M := le_trans hN (le_of_lt hNM)
  have he : Real.exp (2*zeta M) < Real.exp (2*zeta N) := by
    rw [exp_two_zeta M hM,exp_two_zeta N hN]
    exact ratio_strict_decrease N M hN hNM
  have := Real.exp_lt_exp.mp he
  linarith

theorem ratio_injective (N M : ℕ) (hN : 2≤N) (hM : 2≤M) : ratio N=ratio M ↔ N=M := by
  constructor
  · intro he
    by_contra h
    rcases lt_or_gt_of_ne h with hlt|hgt
    · have := ratio_strict_decrease N M hN hlt
      linarith
    · have := ratio_strict_decrease M N hM hgt
      linarith
  · rintro rfl; rfl

theorem zeta_injective (N M : ℕ) (hN : 2≤N) (hM : 2≤M) : zeta N=zeta M ↔ N=M := by
  constructor
  · intro he
    apply (ratio_injective N M hN hM).mp
    rw [← exp_two_zeta N hN,← exp_two_zeta M hM,he]
  · rintro rfl; rfl

theorem shell_ratio_injective : Function.Injective (fun s : Shell => ratio s.value) := by
  intro s t h
  have he := (ratio_injective s.value t.value s.two_le t.two_le).mp h
  cases s
  cases t
  simp_all

theorem ratio_720 : ratio 720 = (721:ℝ)/719 := by norm_num [ratio]
theorem zeta_720_log : zeta 720 = (1/2:ℝ)*Real.log ((721:ℝ)/719) := by
  rw [zeta_half_log 720 (by norm_num),ratio_720]
theorem tanh_zeta_720 : Real.tanh (zeta 720) = (1:ℝ)/720 := by
  simpa using tanh_zeta 720 (by norm_num)

end
end FVLT.VernierOrderV1
