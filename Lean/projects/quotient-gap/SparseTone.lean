import DoubleTone
namespace SparseTone
open Finset

theorem rowError (x y X Y : ℂ) (E : ℝ)
    (h : ‖x-X‖ ≤ E) (k : ‖y-Y‖ ≤ E) :
    ‖(x+y)-(X+Y)‖ ≤ 2*E := by
  rw [show x+y-(X+Y) = (x-X)+(y-Y) by ring]
  linarith [norm_add_le (x-X) (y-Y)]

theorem twoPass (w z v : ℂ) (M R E : ℝ)
    (h : ‖w-z‖ ≤ 2*E*M) (k : ‖z-v‖ ≤ 2*E*R) :
    ‖w-v‖ ≤ 2*E*(M+R) := by
  calc
    _ ≤ ‖w-z‖ + ‖z-v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2*E*(M+R) := by linarith

theorem boxes (s : Finset ℕ) (A : ℕ → ℂ) (M : ℝ)
    (h : ∀ i ∈ s, ‖A i‖ ≤ M) :
    ‖∑ i ∈ s, A i‖ ≤ s.card * M := by
  apply le_trans (norm_sum_le _ _)
  simpa using sum_le_sum h

theorem grouped (s : Finset ℕ) (A : ℕ → ℂ) :
    (∑ i ∈ s, A i)^2 = ∑ i ∈ s, ∑ j ∈ s, A i * A j := by
  rw [sq, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]

theorem budget (d c : ℝ) (_hd : 0 < d) (hc : c ≤ d/8) :
    (1-d+c+d/8) + (1+2*c) ≤ 2-d/2 ∧ 2*c ≤ d/4 := by
  constructor <;> linarith
theorem highBudget (d c : ℝ) (hc : c ≤ d/16) :
    (1 + 2*c - 3*d/4) + (1 + 2*c) ≤ 2 - d/2 := by linarith

theorem primitive (X Y s : ℂ) (M H : ℝ) (hp : 0 < H) (hs : H ≤ ‖s‖)
    (hx : ‖X‖ ≤ M) (hy : ‖Y‖ ≤ M) :
    ‖(Y-X)/s‖ ≤ (M+M)/H := by
  rw [norm_div]
  have ha : ‖Y-X‖ ≤ M+M := le_trans (norm_sub_le Y X) (add_le_add hy hx)
  have hm : 0 ≤ M := le_trans (norm_nonneg X) hx
  gcongr
end SparseTone
#print axioms SparseTone.highBudget
#print axioms SparseTone.primitive
#print axioms SparseTone.rowError
#print axioms SparseTone.twoPass
#print axioms SparseTone.boxes
#print axioms SparseTone.grouped
#print axioms SparseTone.budget
