import CommonPair
open Finset ArithmeticFunction
namespace CommonPair
theorem bound (R : Finset ℕ) :
    |∑ b ∈ R, moebius b| ≤ (R.card : ℤ) := by
  have h := StopRule.tail R id R.card (card_filter_le _ _)
  simp only [id_eq, min_self] at h
  exact abs_le.mpr ⟨h.1, by omega⟩

theorem floorCount (l u Q : ℕ) (pos : 0 < Q) (width : u ≤ 2*l)
    (R : Finset ℕ)
    (eligible : ∀ b, l < b → b ≤ u → b.Coprime Q →
      b ∈ R ∨ ∃ k : ℕ, 0 < k ∧ k*b ≤ u ∧ k*b ≠ b) :
    u/Q - (l/Q+1) ≤ R.card := by
  let f := fun j : ℕ => j*Q+1
  have h : (Ico (l/Q+1) (u/Q)).card ≤ R.card := by
    apply card_le_card_of_injOn f
    · intro j hj
      obtain ⟨a,b⟩ := mem_Ico.mp hj
      have lo : l < f j := by
        unfold f
        exact Nat.lt_succ_of_lt ((Nat.div_lt_iff_lt_mul pos).mp a)
      have hi : f j ≤ u := by
        have := (Nat.le_div_iff_mul_le pos).mp (show j+1 ≤ u/Q by omega)
        unfold f
        rw [Nat.add_mul,one_mul] at this
        omega
      have cop : (f j).Coprime Q := by
        unfold f
        rw [Nat.coprime_comm]
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec Q, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, ← Nat.gcd_rec Q 1]; simp
      rcases eligible (f j) lo hi cop with ok | ⟨k,hk,hub,ne⟩
      · exact ok
      · exact (ne (bare _ _ _ _ _ width lo hub rfl hk)).elim
    · intro j _ k _ e
      exact Nat.eq_of_mul_eq_mul_right pos (Nat.add_right_cancel e)
  simpa using h
#print axioms bound
#print axioms floorCount
end CommonPair
