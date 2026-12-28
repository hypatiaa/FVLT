import Mathlib

namespace Cover13

theorem endpoint_range (l u v r A B : ℤ)
    (ha : l ≤ A ∧ A ≤ u) (hb : v ≤ B ∧ B ≤ r) :
    v-u ≤ B-A ∧ B-A ≤ r-l := by
  omega

theorem abs_range (p a b : ℤ) (h : a ≤ p ∧ p ≤ b) :
    max 0 (max a (-b)) ≤ |p| ∧ |p| ≤ max (-a) b := by
  rw [abs_eq_max_neg]
  omega

theorem stable_base (p a b : ℤ) (h : a ≤ p ∧ p ≤ b)
    (hlo : 16 < max 0 (max a (-b))) (hhi : max (-a) b ≤ 32) :
    16 < |p| ∧ |p| ≤ 32 := by
  have := abs_range p a b h
  omega

theorem possible_layer (p a b T : ℤ) (h : a ≤ p ∧ p ≤ b)
    (active : T < |p| ∧ |p| ≤ 2*T) :
    T < max (-a) b ∧ max 0 (max a (-b)) ≤ 2*T := by
  have := abs_range p a b h
  omega

theorem pair_certificate {ι : Type} (S : Finset ι) (base fixed demand possible : ι → ℕ)
    (W : ℕ) (hb : ∀ i ∈ S, fixed i ≤ base i)
    (hd : ∀ i ∈ S, demand i ≤ possible i)
    (budget : W * (∑ i ∈ S, (possible i)^2) ≤ ∑ i ∈ S, (fixed i)^2) :
    W * (∑ i ∈ S, (demand i)^2) ≤ ∑ i ∈ S, (base i)^2 := by
  exact le_trans (Nat.mul_le_mul_left W (Finset.sum_le_sum
    fun i hi => Nat.pow_le_pow_left (hd i hi) 2))
    (budget.trans (Finset.sum_le_sum fun i hi => Nat.pow_le_pow_left (hb i hi) 2))

theorem join_intervals (P : ℕ → Prop) (a b m : ℕ)
    (left : ∀ x, a ≤ x → x ≤ m → P x)
    (right : ∀ x, m+1 ≤ x → x ≤ b → P x) :
    ∀ x, a ≤ x → x ≤ b → P x := by
  intro x h₁ h₂
  by_cases hx : x ≤ m
  · exact left x h₁ hx
  · exact right x (by omega) h₂

end Cover13

#print axioms Cover13.endpoint_range
#print axioms Cover13.abs_range
#print axioms Cover13.stable_base
#print axioms Cover13.possible_layer
#print axioms Cover13.pair_certificate
#print axioms Cover13.join_intervals
