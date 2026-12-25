import FourSites23
import DivisorTail23
open Finset ArithmeticFunction
namespace Disp23
def c (n : ℕ) : ℤ := if n.Coprime 6 then moebius n else 0
def band (X i : ℕ) := c (X/2+1+i)
theorem unitC (n : ℕ) : |c n| ≤ 1 := by
  unfold c
  split
  · rcases moebius_eq_or n with e|e|e <;> simp [e]
  · simp
theorem actual (X H : ℕ) (K : ℤ) (hk : four (band X) (X-X/2) H ≤ K) :
    (∑ r ∈ shifts H, |corr (band X) (X-X/2) r|)^2 ≤
      (H:ℤ)*(3*H*(↑(X-X/2:ℕ):ℤ)+K) :=
  bandCS _ (fun i => unitC _) _ _ K hk
theorem extreme (X t : ℕ) :
    2 * ∑ r ∈ Ico (X-X/2-t) (X-X/2), |corr (band X) (X-X/2) r| ≤ (t:ℤ)*(t+1) :=
  tailCap _ (fun i => unitC _) _ _
def cut (X H T : ℕ) := (large X H T).filter fun z =>
  X/2 < z.1 ∧ z.1+z.2 ≤ X ∧ Even z.2
theorem divisorSaving (X H T : ℕ) (ht : 0 < T) :
    (∑ z ∈ cut X H T, (|c z.1 * c (z.1 + z.2)| : ℤ) : ℝ) ≤ (X:ℝ)*(2*H)/T := by
  have count := (Nat.cast_le (α := ℝ)).mpr (card_le_card (show cut X H T ⊆ large X H T from filter_subset _ _))
  refine le_trans ?_ (count.trans (largeCap X H T ht))
  calc
    _ ≤ ∑ _z ∈ cut X H T, (1:ℝ) := by
      apply sum_le_sum
      intro z _
      have h : |c z.1 * c (z.1 + z.2)| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (unitC _)).trans (unitC _)
      exact_mod_cast h
    _ = _ := by simp
#print axioms actual
#print axioms extreme
#print axioms divisorSaving
end Disp23
