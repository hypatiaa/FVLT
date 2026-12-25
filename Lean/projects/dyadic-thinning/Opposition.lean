import Family
open Finset WindCap.Family
namespace WindCap.Opposition
variable {n : ℕ}
def opp (a : Blocks n) (i : Fin 36) :=
  (∑ j, max (a i j) 0) * (∑ j, max (-a i j) 0)
theorem difference (a : Blocks n) (i : Fin 36) :
    width a i ^ 2 = total a i ^ 2 + 4 * opp a i := by
  have p : width a i = (∑ j, max (a i j) 0) + ∑ j, max (-a i j) 0 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by simp only [abs_eq_max_neg];omega
  have q : total a i = (∑ j, max (a i j) 0) - ∑ j, max (-a i j) 0 := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by omega
  rw [p,q];unfold opp;ring
def R (a b c : Blocks n) := ∑ i, (opp a i + opp b i + opp c i)
theorem recover (a b c : Blocks n) :
    WindCap.Duet.diag (width a) (width b) (width c) =
    WindCap.Duet.diag (total a) (total b) (total c) + 4 * R a b c := by
  unfold WindCap.Duet.diag R
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [difference, difference b, difference c]
  ring
theorem pay (a b c : Blocks n) (x : ℤ)
    (h : 3 * WindCap.Duet.diag (width a) (width b) (width c) ≤ x + 12 * R a b c) :
    (∑ i, (total a i + total b i + total c i)^2) ≤ x := by
  rw [recover] at h
  apply WindCap.Duet.sufficient
  omega
theorem peak (a : Blocks n) (m : ℤ) (bound : ∀ i, width a i ≤ m) :
    (∑ i, width a i ^ 2) ≤ m * ∑ i, width a i := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (bound i) (by unfold width; positivity)
#print axioms recover
#print axioms pay
#print axioms peak
end WindCap.Opposition
