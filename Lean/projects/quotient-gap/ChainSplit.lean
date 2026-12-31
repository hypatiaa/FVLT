import Mathlib

namespace ChainSplit

theorem contrasts (a b c x y z : ℤ) :
    (a-c = x-z ∧ b-c = y-z) ↔ ∃ t : ℤ, x = a+t ∧ y = b+t ∧ z = c+t := by
  constructor
  · intro h
    exact ⟨z-c, by omega, by omega, by omega⟩
  · rintro ⟨t,hx,hy,hz⟩
    omega

theorem drift (a b c x y z : ℤ) (h : a-c = x-z ∧ b-c = y-z) :
    x+y+z = a+b+c+3*(z-c) := by
  obtain ⟨t,hx,hy,hz⟩ := (contrasts a b c x y z).mp h
  omega

theorem energy (a b c : ℝ) :
    (a+b+c)^2 + 2*((a-c)^2-(a-c)*(b-c)+(b-c)^2) = 3*(a^2+b^2+c^2) := by
  ring

theorem matching (a b h : ℤ) (pos : 0 < h) (hne : a ≠ b)
    (color : (a / h) % 2 = (b / h) % 2) :
    a ≠ b+h ∧ a+h ≠ b ∧ a+h ≠ b+h := by
  have step (x : ℤ) : (x+h)/h = x/h+1 := by
    rw [Int.add_ediv_of_dvd_right (dvd_refl h), Int.ediv_self (by omega : h ≠ 0)]
  constructor
  · intro e
    rw [e, step] at color
    omega
  constructor
  · intro e
    rw [← e, step] at color
    omega
  · omega

theorem split {ι : Type} (S : Finset ι) (E : ι → ℕ) (w : ι → ℤ)
    (cap : ∀ i ∈ S, E i ≤ 2) :
    (∑ i ∈ S, w i) = (∑ i ∈ S, if E i = 0 then w i else 0) +
    (∑ i ∈ S, if E i = 1 then w i else 0) + (∑ i ∈ S, if E i = 2 then w i else 0) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have := cap i hi
  interval_cases E i <;> simp

end ChainSplit
#print axioms ChainSplit.contrasts
#print axioms ChainSplit.drift
#print axioms ChainSplit.energy
#print axioms ChainSplit.matching
#print axioms ChainSplit.split
