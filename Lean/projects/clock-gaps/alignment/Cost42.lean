import Phase42
open Finset ZMod
noncomputable section
namespace Phase42
variable {L : ℕ} [NeZero L]

theorem geom (h : ℕ) (k : ZMod L) :
    dft (cut L h) k = ∑ i ∈ range (L-h), (stdAddChar (-k))^i := by
  rw [dft_apply]
  simp only [cut, smul_eq_mul, mul_ite, mul_one, mul_zero, ← sum_filter]
  refine sum_nbij' ZMod.val (fun i : ℕ => (i : ZMod L)) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro i hi
    have a := mem_range.mp hi
    simp [val_natCast_of_lt (show i < L by omega), a]
  · intros; exact natCast_zmod_val _
  · intro i hi
    exact val_natCast_of_lt (lt_of_lt_of_le (mem_range.mp hi) (Nat.sub_le _ _))
  · intro i _
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, natCast_zmod_val, mul_neg]

theorem chord (k : ZMod L) (hk : 2*k.val ≤ L) :
    4 * (k.val:ℝ) / L ≤ ‖stdAddChar k - 1‖ := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  have e := stdAddChar_coe (N:=L) (k.val : ℤ)
  rw [Int.cast_natCast, natCast_zmod_val, Int.cast_natCast] at e
  rw [e, show 2 * (Real.pi:ℂ) * Complex.I * k.val / L =
    Complex.I * ((Real.pi * (2 * (k.val:ℝ)/L) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  have a := Real.le_sin_mul (x:=2*(k.val:ℝ)/L) (by positivity)
    ((div_le_one hl).mpr (by exact_mod_cast hk))
  rw [show Real.pi * (2*(k.val:ℝ)/L) / 2 = Real.pi / 2 * (2*(k.val:ℝ)/L) by ring]
  apply le_trans _ (le_abs_self _)
  rw [show 4*(k.val:ℝ)/L = 2*(2*(k.val:ℝ)/L) by ring]
  exact mul_le_mul_of_nonneg_left a (by norm_num)

def cost (h : ℕ) (k : ZMod L) : ℝ := ‖dft (cut L h) k‖ / L

theorem small (h : ℕ) (k : ZMod L) (hk : 2*k.val ≤ L) (hp : 0 < k.val) :
    cost h k ≤ 1 / (2 * (k.val:ℝ)) := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  have h1 : ‖stdAddChar (-k)‖ = 1 := Circle.norm_coe _
  have he : ‖stdAddChar k - 1‖ = ‖stdAddChar (-k) - 1‖ := by
    calc
      _ = ‖stdAddChar (-k) * (stdAddChar k - 1)‖ := by rw [norm_mul,h1,one_mul]
      _ = _ := by rw [mul_sub, ← AddChar.map_add_eq_mul, neg_add_cancel,
        AddChar.map_zero_eq_one, mul_one, norm_sub_rev]
  have b : ‖dft (cut L h) k‖ * (4 * (k.val:ℝ) / L) ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left (chord k hk) (norm_nonneg _)).trans ?_
    rw [he, ← norm_mul, geom, geom_sum_mul]
    apply (norm_sub_le _ _).trans
    rw [norm_pow,h1,one_pow,norm_one]
    norm_num
  unfold cost
  rw [div_le_div_iff₀ hl (by positivity)]
  rw [← mul_div_assoc, div_le_iff₀ hl] at b
  linarith
theorem symCost (h : ℕ) (k : ZMod L) : cost h (-k) = cost h k := by
  have h1 : stdAddChar k = star (stdAddChar (-k)) := by
    rw [stdAddChar_apply, stdAddChar_apply, AddChar.map_neg_eq_inv]
    change _ = (starRingEnd ℂ) _
    rw [← Circle.coe_inv_eq_conj, inv_inv]
  unfold cost
  rw [geom, geom, neg_neg, h1]
  simp only [← star_pow, ← star_sum, norm_star]

theorem total (h : ℕ) : ∑ k : ZMod L, cost h k ≤ 2 + Real.log L := by
  let S : Finset (ZMod L) := univ.erase 0
  let b := fun k : ZMod L => (k.val:ℝ)⁻¹
  have nz : ∀ k ∈ S, 0 < k.val := by
    intro k hk
    exact Nat.pos_of_ne_zero fun e => (mem_erase.mp hk).1 ((val_injective L) (by simpa using e))
  have B : ∑ k ∈ S, b k ≤ 1 + Real.log L := by
    apply le_trans _ (harmonic_le_one_add_log L)
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    apply sum_le_sum_of_injOn ZMod.val (val_injective L).injOn
    · intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact mem_Icc.mpr ⟨nz x hx,(val_lt x).le⟩
    · intro i _; exact le_rfl
    · intros; positivity
  have e : ∑ k ∈ S, b (-k) = ∑ k ∈ S, b k := by
    apply sum_nbij' (fun x => -x) (fun x => -x) <;> simp [S]
  have C : (∑ k ∈ S, cost h k) ≤ 1 + Real.log L := by
    have aux : ∑ k ∈ S, 2 * cost h k ≤ ∑ k ∈ S, (b k + b (-k)) := by
      apply sum_le_sum
      intro k hk
      have hn : NeZero k := ⟨(mem_erase.mp hk).1⟩
      have a : 0 ≤ b k := by unfold b; positivity
      have d : 0 ≤ b (-k) := by unfold b; positivity
      by_cases w : 2*k.val ≤ L
      · have p := small h k w (nz k hk)
        rw [one_div, mul_inv] at p
        unfold b at *
        linarith
      · have w' : 2*(-k).val ≤ L := by rw [val_neg_of_ne_zero]; omega
        have p := small h (-k) w' (nz _ (by simp [S, NeZero.ne k]))
        rw [symCost, one_div, mul_inv] at p
        unfold b at *
        linarith
    rw [← mul_sum, sum_add_distrib, e] at aux
    linarith
  have z : cost h (0 : ZMod L) ≤ 1 := by
    unfold cost
    rw [geom, neg_zero, AddChar.map_zero_eq_one]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast]
    exact (div_le_one (by exact_mod_cast NeZero.pos L)).mpr (by exact_mod_cast Nat.sub_le L h)
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod L))]
  unfold S at C
  linarith
#print axioms total
end Phase42
