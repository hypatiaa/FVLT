import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace SurvivorBridge
def wheel (y : ℕ) := ∏ p ∈ (Nat.factorial y).primeFactors, p

theorem commonLabel {n : ℕ} (h : Squarefree n) (y : ℕ) :
    Nat.gcd n (Nat.factorial y) = Nat.gcd n (wheel y) := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    have sq := h.squarefree_of_dvd (Nat.gcd_dvd_left n (Nat.factorial y))
    have sub := Nat.primeFactors_mono (Nat.gcd_dvd_right n (Nat.factorial y))
      (Nat.factorial_pos y).ne'
    exact (Nat.prod_primeFactors_of_squarefree sq) ▸
      (Finset.prod_dvd_prod_of_subset _ _ id sub)
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.prod_primeFactors_dvd _))

theorem sameFibre (s : Finset ℕ) (h : ∀ n ∈ s, Squarefree n) (w : ℕ → ℤ) (y m : ℕ) :
    (∑ n ∈ s, if n / Nat.gcd n (Nat.factorial y) = m then w n else 0) =
    ∑ n ∈ s, if n / Nat.gcd n (wheel y) = m then w n else 0 := by
  apply Finset.sum_congr rfl
  intro n hn
  rw [commonLabel (h n hn)]

#print axioms sameFibre
end SurvivorBridge
