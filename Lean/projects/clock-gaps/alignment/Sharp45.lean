import Ten45
open Finset Rect43 Gain45 Ten45
open scoped Classical
namespace Sharp45
theorem explicitTen (L g : ℕ) (hg : 0 < g) (h3 : ¬3 ∣ L)
    (same : ℕ → ℕ → ℕ → Prop) :
    18*(g:ℤ)^2 * (∑ t ∈ gaps L g, (((band L g t).card : ℤ) + 2 * forward L g t (Icc 1 10) (same t))) ≤ 35*(L:ℤ)*(L^4+6*g) := by
  have h : ∀ t ∈ gaps L g, forward L g t (Icc 1 10) (same t) ≤ ((band L g t).card:ℤ)*(if 3 ∣ t then 10 else 3) := by
    intro t ht
    unfold forward
    refine (sum_le_card_nsmul _ _ (if 3 ∣ t then (10:ℤ) else 3) ?_).trans ?_
    · intro u hu
      let B := (Icc 1 10).filter fun d => u+d*L ∈ band L g t ∧ same t u (u+d*L)
      have hb : B.card ≤ if 3 ∣ t then 10 else 3 := by
        split_ifs with hdiv
        · exact (card_filter_le _ _).trans (by decide)
        · apply le_trans _ (show (Icc 1 10 |>.filter fun d : ℕ => 3 ∣ d).card ≤ 3 by decide)
          apply card_le_card
          intro d hd
          obtain ⟨hd',hv,_⟩ := mem_filter.mp hd
          exact mem_filter.mpr ⟨hd', (Shift44.support h3 hu hv).resolve_left hdiv⟩
      calc
        _ ≤ ∑ _d ∈ B, (1:ℤ) := by
          apply sum_le_sum
          intro d _
          nlinarith [MicaD45.pairWeight_sq_le_one t u, MicaD45.pairWeight_sq_le_one t (u+d*L),sq_nonneg (pairWeight t u - pairWeight t (u+d*L))]
        _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,mul_one]; split_ifs at * <;> exact_mod_cast hb
    · simp
  let T := gaps L g
  let U := T.filter fun t => 3 ∣ t
  let n := fun t => (band L g t).card
  have hc := easy L g (L/(2*g)) (by
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mod_lt L (show 0 < 2*g by omega)
    have := Nat.mod_add_div L (2*g)
    omega)
  have ht : 2*g*T.card ≤ L := (Nat.mul_le_mul_left _ hc).trans (Nat.mul_div_le _ _)
  have mass (V : Finset ℕ) : 3*g*(∑ t ∈ V, n t) ≤ V.card*(L^4+6*g) := by
    rw [mul_sum]
    simpa only [sum_const,smul_eq_mul] using sum_le_sum (s:=V) (fun t _ => third_size L g t hg)
  have total : 18*g^2*(7*(∑ t ∈ T, n t) + 14*(∑ t ∈ U, n t)) ≤ 35*L*(L^4+6*g) := by
    have hu : 6*g*U.card ≤ L := tripleCount L g hg
    nlinarith only [Nat.mul_le_mul_left (2*g) (mass T),Nat.mul_le_mul_left (6*g) (mass U), Nat.mul_le_mul_right (L^4+6*g) ht,Nat.mul_le_mul_right (L^4+6*g) hu]
  apply le_trans _ (show 18*(g:ℤ)^2*(7*(∑ t ∈ T, (n t:ℤ)) + 14*(∑ t ∈ U, (n t:ℤ))) ≤ 35*(L:ℤ)*(L^4+6*g) by exact_mod_cast total)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold U
  rw [sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro t ht'
  have hh := h t ht'
  unfold n
  split_ifs at * <;> linarith
end Sharp45
