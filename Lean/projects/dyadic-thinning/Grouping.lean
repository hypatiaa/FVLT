import Family
open Finset
namespace WindCap.Grouping
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
theorem normCap (w : I → J → ℤ) (b : J → ℤ)
    (hb : ∀ j, 0 ≤ b j) (h : ∀ j, ∑ i, w i j ^ 2 ≤ b j ^ 2) :
    (∑ i, (∑ j, w i j)^2) ≤ (∑ j, b j)^2 := by
  have cross (j k : J) : ∑ i, w i j * w i k ≤ b j * b k := by
    have c := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset I) (fun i => w i j) (fun i => w i k)
    have d := mul_le_mul (h j) (h k) (by positivity) (by positivity)
    have r := c.trans d
    rw [← mul_pow] at r
    exact le_of_sq_le_sq r (mul_nonneg (hb j) (hb k))
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [sum_comm]
  exact sum_le_sum fun k _ => cross k j
open WindCap.Family
theorem grouped {n : ℕ} (a b c : Blocks n) (group : Fin 36 → K) [DecidableEq K]
    (cap : K → Fin n → ℤ) (x : ℤ) (pos : ∀ k j, 0 ≤ cap k j)
    (localBound : ∀ k j, (∑ i : Fin 36, (if group i = k then
       |a i j| + |b i j| + |c i j| else 0)^2) ≤ cap k j ^ 2)
    (globalBound : (∑ k, (∑ j, cap k j)^2) ≤ x) :
    (∑ i, (total a i + total b i + total c i)^2) ≤ x := by
  let w := fun (k : K) (i : Fin 36) (j : Fin n) =>
    if group i = k then |a i j| + |b i j| + |c i j| else 0
  have p : (∑ k, ∑ i, (∑ j, w k i j)^2) ≤ x :=
    le_trans (sum_le_sum (fun k _ => normCap (w k) (cap k) (pos k) (localBound k))) globalBound
  rw [sum_comm] at p
  refine (direct a b c).trans (le_trans ?_ p)
  refine sum_le_sum fun i _ => ?_
  simp [w, width, sum_add_distrib]
#print axioms normCap
#print axioms grouped
end WindCap.Grouping
