import Family
open Finset
namespace WindCap.Family
def contrast (a b c : Fin 36 → ℤ) :=
  ∑ i, ((a i-b i)^2 + (b i-c i)^2 + (c i-a i)^2)
theorem refund (a b c : Fin 36 → ℤ) :
    (∑ i, (a i+b i+c i)^2) + contrast a b c = 3 * Duet.diag a b c := by
  unfold contrast Duet.diag
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intros
  ring
theorem sharper {n : ℕ} (a b c : Blocks n) (x : ℤ)
    (cap : 3 * Duet.diag (width a) (width b) (width c) ≤
      x + contrast (width a) (width b) (width c)) :
    (∑ i, (total a i + total b i + total c i)^2) ≤ x := by
  rw [← refund] at cap
  exact (direct a b c).trans (le_of_add_le_add_right cap)
#print axioms refund
#print axioms sharper
end WindCap.Family
