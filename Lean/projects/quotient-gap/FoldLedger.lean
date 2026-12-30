import SparseStrip

namespace FoldLedger

theorem collision (s k R : ℕ) (code : (Fin s → Bool) → Fin k → Fin R)
    (h : R^k < 2^s) : ∃ a b, a ≠ b ∧ code a = code b := by
  by_contra! missing
  have inj : Function.Injective code := by
    intro a b hab
    by_contra ne
    exact missing a b ne hab
  have le := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at le
  exact (Nat.not_le.mpr h) le

theorem center (v D t : ℤ) (h : |v| ≤ D) : |v*t| ≤ D*|t| := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

theorem slide {α : Type} (I : Finset α) (w u v f : α → ℤ) (t : ℤ)
    (h : ∑ i ∈ I, u i*f i = ∑ i ∈ I, v i*f i) :
    ∑ i ∈ I, (w i + t*(u i-v i))*f i = ∑ i ∈ I, w i*f i := by
  simp_rw [add_mul, mul_assoc t, sub_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, h]
  ring

theorem legal (w t u v : ℤ) (hw : 0 ≤ w) (ht : 0 ≤ t)
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1)
    (cut : v = 1 → t ≤ w) : 0 ≤ w + t*(u-v) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all
  omega

theorem drop (t : ℤ) : t+t*(0-1) = 0 := by ring

theorem twoPass {α : Type} (I : Finset α) (x y z : α → ℤ) (K : α → α → ℤ)
    (left : ∑ i ∈ I, y i*(∑ j ∈ I, K i j*x j) =
      ∑ i ∈ I, x i*(∑ j ∈ I, K i j*x j))
    (right : ∑ j ∈ I, z j*(∑ i ∈ I, K i j*y i) =
      ∑ j ∈ I, x j*(∑ i ∈ I, K i j*y i)) :
    ∑ i ∈ I, y i*(∑ j ∈ I, K i j*z j) =
      ∑ i ∈ I, x i*(∑ j ∈ I, K i j*x j) := by
  rw [← left]
  simp only [Finset.mul_sum] at right ⊢
  rw [Finset.sum_comm, Finset.sum_comm (s := I) (t := I) (f := fun i j => y i * (K i j * x j))]
  simpa only [mul_comm, mul_assoc, mul_left_comm] using right

theorem detail (p q a b : ℚ) (hp : p = a) (hq : q = b) :
    p-q = a-b := by rw [hp,hq]

theorem polar (a b c d : ℤ) (h : b = c) :
    (a+b+c+d)-(a-b-c+d) = 4*b := by rw [h]; ring

end FoldLedger
#print axioms FoldLedger.collision
#print axioms FoldLedger.center
#print axioms FoldLedger.slide
#print axioms FoldLedger.legal
#print axioms FoldLedger.drop
#print axioms FoldLedger.twoPass
#print axioms FoldLedger.detail
#print axioms FoldLedger.polar
