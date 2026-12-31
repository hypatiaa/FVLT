import TwinSine
open Finset
noncomputable section
namespace LiftCost

def K (n a b : ℝ) : ℝ := if 3*n^2 < 2*a*b ∧ 2*a*b ≤ 4*n^2 then 2 else 1
def Low (n a : ℝ) := n < a ∧ a ≤ 11*n/10
def High (n a : ℝ) := 3*n/2 < a ∧ a ≤ 8*n/5

theorem separate {n a b : ℝ} (hn : 0 < n) (ha : Low n a) (hb : High n b) :
    a < b ∧ b^2 < 3*n^2 := by
  unfold Low at ha
  unfold High at hb
  constructor
  · linarith
  · nlinarith [mul_nonneg (show 0 ≤ 8*n/5-b by linarith) (show 0 ≤ 8*n/5+b by linarith)]

theorem lowBlock {n a b : ℝ} (hn : 0 < n) (ha : Low n a) (hb : Low n b) :
    K n a b = 1 := by
  unfold Low at *
  have h : 2*a*b ≤ 3*n^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 11*n/10-a by linarith) (show 0 ≤ b by linarith),
      mul_nonneg hn.le (show 0 ≤ 11*n/10-b by linarith)]
  exact ite_eq_right (fun x => (not_lt_of_ge h) x.1)

theorem highBlock {n a b : ℝ} (hn : 0 < n) (ha : High n a) (hb : High n b) :
    K n a b = 1 := by
  unfold High at *
  have h : 4*n^2 < 2*a*b := by
    nlinarith [mul_pos (show 0 < a-3*n/2 by linarith) (show 0 < b by linarith),
      mul_pos hn (show 0 < b-3*n/2 by linarith)]
  exact ite_eq_right (fun x => (not_le_of_gt h) x.2)

theorem crossBlock {n a b : ℝ} (hn : 0 < n) (ha : Low n a) (hb : High n b) :
    K n a b = 2 := by
  unfold Low at ha
  unfold High at hb
  apply ite_eq_left
  constructor
  · nlinarith [mul_pos (show 0 < a-n by linarith) (show 0 < b by linarith),
      mul_pos hn (show 0 < b-3*n/2 by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ 11*n/10-a by linarith) (show 0 ≤ b by linarith),
      mul_nonneg hn.le (show 0 ≤ 8*n/5-b by linarith)]

variable {m : ℕ}
def Q (x y : Fin m → ℝ) : ℝ :=
  (∑ i, x i)^2 + 4*(∑ i, x i)*(∑ i, y i) + (∑ i, y i)^2
def cost (d e x y : Fin m → ℝ) : ℝ := ∑ i, (d i*(x i)^2 + e i*(y i)^2)

theorem blockSum (n : ℝ) (hn : 0 < n) (a b x y : Fin m → ℝ)
    (ha : ∀ i, Low n (a i)) (hb : ∀ i, High n (b i)) :
    (∑ i, ∑ j, (K n (a i) (a j)*x i*x j + 2*K n (a i) (b j)*x i*y j +
      K n (b i) (b j)*y i*y j)) = Q x y := by
  simp only [lowBlock hn (ha _) (ha _), highBlock hn (hb _) (hb _),
    crossBlock hn (ha _) (hb _), one_mul, sum_add_distrib, ← mul_sum, ← sum_mul, Q]
  ring

theorem contrast (m : ℕ) :
    Q (m := m) (fun _ => 1) (fun _ => -1) = -2*(m:ℝ)^2 := by
  simp [Q]
  ring

theorem diagonal (d e : Fin m → ℝ) (c : ℝ)
    (h : ∀ x y, 0 ≤ cost d e x y + Q x y + c*((∑ i, x i)+(∑ i, y i))^2) :
    2*(m:ℝ)^2 ≤ ∑ i, (d i+e i) := by
  have t := h (fun _ => 1) (fun _ => -1)
  rw [contrast] at t
  simp [cost] at t ⊢
  linarith

theorem orientation (d e x y : Fin m → ℝ)
    (hx : ∀ i, (x i)^2 = 1) (hy : ∀ i, (y i)^2 = 1) :
    cost d e x y = ∑ i, (d i+e i) := by
  simp [cost,hx,hy]

theorem price (d e x y : Fin m → ℝ) (c : ℝ)
    (h : ∀ u v, 0 ≤ cost d e u v + Q u v + c*((∑ i, u i)+(∑ i, v i))^2)
    (hx : ∀ i, (x i)^2 = 1) (hy : ∀ i, (y i)^2 = 1) :
    2*(m:ℝ)^2 ≤ cost d e x y := by
  rw [orientation d e x y hx hy]
  exact diagonal d e c h

theorem correlated (x y : Fin m → ℝ) :
    |Q x y| ≤ 3*((∑ i, x i)^2 + (∑ i, y i)^2) := by
  unfold Q
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ((∑ i, x i)+(∑ i, y i)), sq_nonneg ((∑ i, x i)-(∑ i, y i))]

end LiftCost

#print axioms LiftCost.separate
#print axioms LiftCost.lowBlock
#print axioms LiftCost.highBlock
#print axioms LiftCost.crossBlock
#print axioms LiftCost.blockSum
#print axioms LiftCost.contrast
#print axioms LiftCost.diagonal
#print axioms LiftCost.orientation
#print axioms LiftCost.price
#print axioms LiftCost.correlated
