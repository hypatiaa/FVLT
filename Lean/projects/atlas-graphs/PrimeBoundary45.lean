import Mathlib
namespace PrimeBoundary45
/-- x = A*r = m*p, y = m*q. A move must insert a previously absent prime. -/
theorem forced {A B r m p q : ℕ} (ha : 0 < A) (hb : B ≠ 1) (hc : ¬ Nat.Prime B)
    (hd : Nat.Coprime B (A*r)) (hr : Nat.Prime r) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hn : ¬ q ∣ A*r) (hx : m*p = A*r) (hy : A ∣ m*q ∨ B ∣ m*q) : p = r := by
  rcases hy with h|h
  · have hAQ : Nat.Coprime A q :=
      (hq.coprime_iff_not_dvd.mpr fun d => hn (dvd_mul_of_dvd_left d r)).symm
    obtain ⟨t,ht⟩ := hAQ.dvd_of_dvd_mul_right h
    rw [ht,mul_assoc] at hx
    have he := Nat.eq_of_mul_eq_mul_left ha hx
    exact (Nat.prime_dvd_prime_iff_eq hp hr).mp ⟨t,he.symm.trans (mul_comm t p)⟩
  · rw [← hx] at hd
    have hBm := (Nat.coprime_mul_iff_right.mp hd).1
    have hBq := hBm.dvd_of_dvd_mul_left h
    rcases (Nat.dvd_prime hq).mp hBq with h1|he
    · exact (hb h1).elim
    · exact (hc (he.symm ▸ hq)).elim

theorem noTwo {A B r : ℕ} (ha : 0 < A) (hb : B ≠ 1) (hc : ¬ Nat.Prime B)
    (hd : Nat.Coprime B (A*r)) (hr : Nat.Prime r) :
    let allowed := fun p => Nat.Prime p ∧ ∃ m q : ℕ, Nat.Prime q ∧ ¬ q ∣ A*r ∧
      m*p = A*r ∧ (A ∣ m*q ∨ B ∣ m*q)
    ∀ p s, allowed p → allowed s → p = s := by
  intro allowed p s h k
  obtain ⟨hp,m,q,hq,hn,hx,hy⟩ := h
  obtain ⟨hs,l,t,ht,hn',hx',hy'⟩ := k
  exact (forced ha hb hc hd hr hp hq hn hx hy).trans
    (forced ha hb hc hd hr hs ht hn' hx' hy').symm
#print axioms noTwo
end PrimeBoundary45
