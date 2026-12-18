import CompositeTwists

namespace FareyComposite
open Finset
open scoped Classical
noncomputable section
variable {r : ℕ}

/-- The part of the actual twist with floor(Y/h) at most J. -/
def smallQuotientTwist (Y J : ℕ) (ψ : DirichletCharacter ℂ r) : ℂ :=
  ∑ h ∈ (Icc (Y / (J+1) + 1) Y).filter (fun h => h.Coprime r),
    (mertens (Y/h) : ℂ) * ψ h

theorem twist_split_at_quotient (Y J : ℕ) (ψ : DirichletCharacter ℂ r) :
    twistSum Y 1 ψ =
    (∑ h ∈ (Icc 1 (Y/(J+1))).filter (fun h => h.Coprime r),
      (mertens (Y/h) : ℂ) * ψ h) + smallQuotientTwist Y J ψ := by
  simp only [twistSum, Nat.div_one, one_mul, smallQuotientTwist]
  rw [← sum_union]
  · congr 1
    ext h
    generalize he : Y / (J+1) = b
    have hb : b ≤ Y := he ▸ Nat.div_le_self Y (J+1)
    simp only [mem_filter, mem_Icc, mem_union]
    omega
  · refine disjoint_left.mpr ?_
    intro h hh ht
    have h₁ := (mem_Icc.mp (mem_filter.mp hh).1).2
    have h₂ := (mem_Icc.mp (mem_filter.mp ht).1).1
    omega

theorem smallQuotient_eq_intervals (Y J : ℕ) (ψ : DirichletCharacter ℂ r) :
    smallQuotientTwist Y J ψ =
    ∑ j ∈ Icc 1 J, (ArithmeticFunction.moebius j : ℂ) *
      ∑ h ∈ (Icc (Y/(J+1)+1) (Y/j)).filter (fun h => h.Coprime r), ψ h := by
  classical
  let H := Y / (J+1)
  let S := (Icc (H+1) Y).filter (fun h => h.Coprime r)
  have row (h : ℕ) (hh : h ∈ S) :
      (Icc 1 J).filter (fun j => h*j ≤ Y) = Icc 1 (Y/h) := by
    have hgt : H < h := (mem_Icc.mp (mem_filter.mp hh).1).1
    have hp : 0 < h := Nat.zero_lt_of_lt hgt
    have hcap : Y/h < J+1 := by
      rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm]
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < J+1)).mp hgt
    ext j
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hj,_⟩, hm⟩
      exact ⟨hj,(Nat.le_div_iff_mul_le hp).mpr (Nat.mul_comm j h ▸ hm)⟩
    · rintro ⟨hj, hl⟩
      exact ⟨⟨hj,hl.trans (Nat.le_of_lt_succ hcap)⟩,
        Nat.mul_comm h j ▸ (Nat.le_div_iff_mul_le hp).mp hl⟩
  have col (j : ℕ) (hj : j ∈ Icc 1 J) :
      S.filter (fun h => h*j ≤ Y) = (Icc (H+1) (Y/j)).filter (fun h => h.Coprime r) := by
    have jp := (mem_Icc.mp hj).1
    have := Nat.div_le_self Y j
    ext h
    simp only [S, mem_filter, mem_Icc, Nat.le_div_iff_mul_le jp]
    constructor
    · rintro ⟨⟨⟨hH, _⟩, hc⟩, hY⟩
      exact ⟨⟨hH,hY⟩,hc⟩
    · rintro ⟨⟨hH,hY⟩,hc⟩
      exact ⟨⟨⟨hH, le_trans ((Nat.le_div_iff_mul_le jp).mpr hY) this⟩,hc⟩,hY⟩
  change (∑ h ∈ S, _) = _
  calc
    _ = ∑ h ∈ S, ∑ j ∈ Icc 1 J, if h*j ≤ Y then
          (ArithmeticFunction.moebius j : ℂ) * ψ h else 0 := by
        apply sum_congr rfl
        intro h hh
        rw [← sum_filter, row h hh, ← sum_mul]
        simp [mertens]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      rw [← sum_filter, col j hj, mul_sum]

/-- The analytic input C is a uniform bound for ordinary character intervals. -/
theorem smallQuotient_norm_le (Y J : ℕ) (ψ : DirichletCharacter ℂ r) (C : ℝ)
    (hI : ∀ j ∈ Icc 1 J, ‖∑ h ∈ (Icc (Y/(J+1)+1) (Y/j)).filter
      (fun h => h.Coprime r), ψ h‖ ≤ C) :
    ‖smallQuotientTwist Y J ψ‖ ≤ J * C := by
  rw [smallQuotient_eq_intervals]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Icc 1 J, C := by
      apply sum_le_sum
      intro j hj
      rw [norm_mul]
      have hm : ‖(ArithmeticFunction.moebius j : ℂ)‖ ≤ 1 := by
        rcases ArithmeticFunction.moebius_eq_or j with h | h | h <;> simp [h]
      exact (mul_le_mul hm (hI j hj) (norm_nonneg _) zero_le_one).trans (by simp)
    _ = _ := by simp

/-- Parseval with the original uncentred residue weight gives a uniform constant. -/
theorem weight_mass_le_one (r : ℕ) [NeZero r] :
    (∑ ψ : DirichletCharacter ℂ r, ‖characterWeight ψ‖^2) ≤ 1 := by
  unfold characterWeight
  rw [parseval]
  have ht : (0:ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne r))
  rw [inv_mul_le_iff₀ ht, mul_one]
  calc
    _ ≤ ∑ _a : (ZMod r)ˣ, (1:ℝ) := by
      apply sum_le_sum
      intro a _
      have hval : ((a : ZMod r).val : ℝ) ≤ r := by exact_mod_cast (a : ZMod r).val_lt.le
      have hr : (0:ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
      have hn : ‖residueWeight (a : ZMod r)‖ ≤ 1 := by
        rw [residueWeight, norm_div, norm_neg, Complex.norm_natCast, Complex.norm_natCast, div_le_one hr]
        exact hval
      simpa using pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ = _ := by simp [ZMod.card_units_eq_totient]

/-- Actual odd character energy. C may be supplied by an ordinary character-sum bound. -/
theorem smallQuotient_sectorEnergy_le (Y J r : ℕ) [NeZero r] (C : ℝ)
    (hI : ∀ ψ : DirichletCharacter ℂ r, ψ.Odd → ∀ j ∈ Icc 1 J,
      ‖∑ h ∈ (Icc (Y/(J+1)+1) (Y/j)).filter (fun h => h.Coprime r), ψ h‖ ≤ C) :
    (∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.Odd,
      ‖characterWeight ψ * smallQuotientTwist Y J ψ‖^2) ≤ (J*C)^2 := by
  classical
  let S := (univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.Odd
  have hm : (∑ ψ ∈ S, ‖characterWeight ψ‖^2) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)).trans (weight_mass_le_one r)
  calc
    _ ≤ ∑ ψ ∈ S, ‖characterWeight ψ‖^2 * (J*C)^2 := by
      apply sum_le_sum
      intro ψ hψ
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (smallQuotient_norm_le Y J ψ C (hI ψ (mem_filter.mp hψ).2)) 2) (sq_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      simpa using mul_le_mul_of_nonneg_right hm (sq_nonneg ((J:ℝ)*C))

end
end FareyComposite
