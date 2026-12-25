import BareFloor
open Finset ArithmeticFunction
namespace StopRule
theorem pruned (l u : ℕ) (A T : Finset ℕ) (a r : ℕ → ℕ)
    (pool : Finset (ℕ × ℕ × ℕ))
    (enumAll : ∀ z, candidate l u A z → z ∈ pool)
    (data : ∀ b ∈ T, a b ∈ A ∧ a b * r b = b ∧ l < b ∧ b ≤ u ∧
      1 < r b ∧ (r b).Coprime 6 ∧ 43 ≤ (r b).minFac) :
    (T.filter fun b => ¬ (r b).Prime).card ≤ (pool.filter fun z => z.1*(z.2.1*z.2.2) ∈ T).card := by
  have back (b : ℕ) (hb : b ∈ T) :
      (witness a r b).1 * ((witness a r b).2.1 * (witness a r b).2.2) = b := by
    simp only [witness, Nat.mul_div_cancel' (Nat.minFac_dvd _)]
    exact (data b hb).2.1
  apply card_le_card_of_injOn (witness a r)
  · intro b hb
    obtain ⟨ht,comp⟩ := mem_filter.mp hb
    obtain ⟨ha,_,hl,hu,hr,co,hp⟩ := data b ht
    have prime := Nat.minFac_prime (show r b ≠ 1 by omega)
    have small := Nat.minFac_sq_le_self (show 0 < r b by omega) comp
    refine mem_filter.mpr ⟨?_, ?_⟩
    swap
    · rw [back b ht]; exact ht
    apply enumAll
    unfold candidate
    rw [back b ht]
    exact ⟨ha,hp,prime,(Nat.le_div_iff_mul_le prime.pos).mpr (by simpa [sq,witness] using small),
      Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd (Nat.minFac_dvd _)) co,hl,hu⟩
  · intro b hb c hc eq
    exact (back b (mem_filter.mp hb).1).symm.trans
      ((congrArg (fun z : ℕ × ℕ × ℕ => z.1*(z.2.1*z.2.2)) eq).trans (back c (mem_filter.mp hc).1))

theorem obstruction (l u Q R U : ℕ) (p : 0 < Q)
    (floorBound : u/Q - (l/Q+1) ≤ R)
    (size : U ≤ u-l) (wide : 4*Q*Q < u-l) : U < R*R := by
  have hu := Nat.mod_add_div u Q
  have hl := Nat.mod_add_div l Q
  have sm := Nat.mod_lt u p
  have hh := Nat.mul_le_mul_left Q (show u/Q ≤ R + l/Q + 1 by omega)
  have wide2 : l + 4*Q*Q < u := by omega
  have size2 : l + U ≤ u := by omega
  rw [mul_add, mul_add, mul_one] at hh
  have span : u ≤ l + Q*R + 2*Q := by omega
  have large : 2*Q < R := by
    by_contra! bad
    nlinarith [Nat.mul_le_mul_left Q bad]
  nlinarith [Nat.mul_lt_mul_of_pos_right large (show 0 < R by omega), Nat.mul_le_mul_left Q (show 2 ≤ R by omega)]
#print axioms pruned
#print axioms obstruction
end StopRule
