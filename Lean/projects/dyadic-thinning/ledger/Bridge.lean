import Boundary
open Finset
namespace WindCap.Gram
open WindCap.Family
variable {n : ℕ} (a b c : Blocks n)
def col (i : Fin 36) (j : ℕ) : ℚ :=
  if h : j < n then |(signed a b c i ⟨j,h⟩ : ℚ)| else 0
def energy (j : ℕ) := ∑ i, col a b c i j ^ 2
theorem link : (W a b c : ℚ) ≤ price (energy a b c) n := by
  have e (t : ℕ) : price (energy a b c) t =
      ∑ i, price (fun j => col a b c i j ^ 2) t := by
    induction t with
    | zero => simp [price]
    | succ t ih => simp only [price, ih, energy, mul_sum, sum_add_distrib]
  rw [e]
  unfold W
  push_cast
  apply sum_le_sum
  intro i _
  have g := geometric (col a b c i) n
  rw [← Fin.sum_univ_eq_sum_range] at g
  simpa [col] using g
theorem sufficient (x : ℤ) (h : price (energy a b c) n ≤ (x : ℚ)) :
    (∑ i, (total a i + total b i + total c i)^2) ≤ x := by
  have hw : W a b c ≤ x := by exact_mod_cast (link a b c).trans h
  apply positiveBudget
  exact (sum_le_sum fun j _ => sum_le_sum fun k _ =>
    merge a b c (by decide : 0 < 36) j k).trans
    ((widthTransfer a b c (by decide : 0 < 36) (dvd_refl 36)).trans hw)
theorem splitCap (x : ℤ)
    (h : 4 * W a 0 0 ≤ x) (r : 4 * W 0 b c ≤ x) :
    W a b c ≤ x := by
  have e : W a b c ≤ 2 * W a 0 0 + 2 * W 0 b c := by
    unfold W
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have le : (∑ j, |signed a b c i j|) ≤
        (∑ j, |signed a 0 0 i j|) + ∑ j, |signed 0 b c i j| := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro j _
      simpa [signed, add_assoc] using abs_add_le (a i j) (b i j + c i j)
    apply (pow_le_pow_left₀ (by positivity) le 2).trans
    nlinarith [sq_nonneg ((∑ j, |signed a 0 0 i j|) - ∑ j, |signed 0 b c i j|)]
  omega
#print axioms link
#print axioms sufficient
#print axioms splitCap
end WindCap.Gram
