import TwinRise

namespace WindowGate

theorem outside (x y t l u : ℤ) (hx : l < x ∧ x < u) (hy : l < y ∧ y < u)
    (ho : t ≤ l ∨ u ≤ t) : (x ≤ t ↔ y ≤ t) := by
  omega

theorem block (M A B C P U V : ℤ) (h : M = A+B+C) :
    2*(M^2 + P + 2*A*B + 2*(A*C-U) + 2*V) =
      3*M^2 - (M-2*A)^2 + 2*P + 4*(V-U) := by
  rw [h]
  ring

theorem preserve (A B C p q : ℤ) (hp : p = 0) (hq : q = 0) :
    (A-p)+(B-q)+C = A+B+C ∧ A-p = A ∧ B-q = B := by
  omega

theorem localize {α : Type} (V J : Finset α) (f g b : α → ℤ)
    (hj : J ⊆ V) (hz : ∀ i ∈ V, i ∉ J → b i = 0)
    (hg : ∀ i ∈ J, g i = f i) :
    ∑ i ∈ V, (f i + g i)*b i = 2 * ∑ i ∈ J, f i*b i := by
  rw [← Finset.sum_subset hj (f := fun i => (f i + g i)*b i)
    (fun i hi hn => by rw [hz i hi hn, mul_zero]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hg i hi]
  ring

theorem overlap {β : Type} (I : Finset β) (s d : β → ℤ)
    (hs : ∀ i ∈ I, |s i| ≤ 1) :
    |∑ i ∈ I, s i * d i| ≤ ∑ i ∈ I, |d i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i hi => ?_
  rw [abs_mul]
  simpa using mul_le_mul_of_nonneg_right (hs i hi) (abs_nonneg (d i))

theorem budget {α β : Type} (J : Finset α) (I : Finset β) (f : α → ℤ)
    (s : β → ℤ) (d : α → β → ℤ) (W G : ℤ)
    (hs : ∀ i ∈ I, |s i| ≤ 1) (hf : ∀ a ∈ J, |f a| ≤ 1)
    (h : W-G = 2 * ∑ a ∈ J, f a * ∑ i ∈ I, s i*d a i) :
    |W-G| ≤ 2 * ∑ i ∈ I, ∑ a ∈ J, |d a i| := by
  rw [h, abs_mul, abs_of_nonneg (by decide : (0:ℤ) ≤ 2), Finset.sum_comm (s := I)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by decide)
  refine Finset.sum_le_sum fun a ha => ?_
  rw [abs_mul]
  exact (show |f a| * _ ≤ |∑ i ∈ I, s i*d a i| from by
    simpa using mul_le_mul_of_nonneg_right (hf a ha) (abs_nonneg (∑ i ∈ I, s i*d a i))).trans
      (overlap I s (d a) hs)

theorem residual (W G T : ℤ) (h : |W-G| ≤ 2*T) :
    |G| ≤ |W| + 2*T ∧ |W| ≤ |G| + 2*T := by
  rw [abs_le] at h
  simp only [abs_eq_max_neg]
  omega

theorem stackCost {α : Type} (V J : Finset α) (B : α → ℤ) (h : ℤ)
    (hj : J ⊆ V) (hb : ∀ a ∈ J, B a = -h) :
    (J.card : ℤ)*h^2 ≤ ∑ a ∈ V, B a ^ 2 := by
  exact TwinRise.plateau V J B h hj hb

theorem surviving {α : Type} (V C : Finset α) (g : α → ℤ)
    (hc : C ⊆ V) (hs : ∀ a ∈ C, |g a| = 1) :
    (C.card : ℤ) ≤ ∑ a ∈ V, |g a| := by
  calc
    _ = ∑ _a ∈ C, (1:ℤ) := by simp
    _ = ∑ a ∈ C, |g a| := Finset.sum_congr rfl fun a ha => (hs a ha).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hc (fun i _ _ => abs_nonneg _)

end WindowGate
#print axioms WindowGate.outside
#print axioms WindowGate.block
#print axioms WindowGate.preserve
#print axioms WindowGate.localize
#print axioms WindowGate.overlap
#print axioms WindowGate.budget
#print axioms WindowGate.residual
#print axioms WindowGate.stackCost
#print axioms WindowGate.surviving
