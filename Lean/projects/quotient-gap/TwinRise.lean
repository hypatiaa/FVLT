import EdgeFilter

namespace TwinRise

theorem low (n a x : ℤ) (h : a^2 ≤ 3*n^2)
    (h' : 3*x^2 < 4*n^2) : 2*a*x ≤ 4*n^2 := by
  nlinarith [sq_nonneg (2*a-3*x)]

theorem high (n a y : ℤ) (hn : 0 < n) (ha : n < a) (hy : 3*n < 2*y) :
    3*n^2 < 2*a*y := by
  nlinarith

theorem scale (a n y : ℤ) : 2*a*y ≤ 4*n^2 ↔ a*(3*y) ≤ 6*n^2 := by
  constructor <;> intro h <;> nlinarith

theorem row {α : Type} (I : Finset α) (s l u : α → ℤ) (hz : ∑ i ∈ I, s i = 0) :
    (∑ i ∈ I, s i * ((2-l i) + (1+u i))) = ∑ i ∈ I, s i * (u i-l i) := by
  calc
    _ = ∑ i ∈ I, (3*s i + s i*(u i-l i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hz]; ring

theorem separate (x y X Y t : ℤ) (h : max x y < min X Y)
    (e : ¬ (x ≤ t ↔ y ≤ t)) : (X ≤ t ↔ Y ≤ t) := by
  omega

theorem sync {α : Type} (I : Finset α) (s l u : α → ℤ)
    (hs : ∀ i ∈ I, |s i| ≤ 1) (hd : ∀ i ∈ I, |u i-l i| ≤ 1)
    (he : ∀ i ∈ I, ∀ j ∈ I, u i ≠ l i → u j ≠ l j → i = j) :
    |∑ i ∈ I, s i * (u i-l i)| ≤ 1 := by
  by_cases h : ∃ i ∈ I, u i ≠ l i
  · obtain ⟨i,hi,hi'⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi, abs_mul]
    · simpa using mul_le_mul (hs i hi) (hd i hi) (abs_nonneg _) (by decide : (0:ℤ) ≤ 1)
    · intro j hj hji
      have eq : u j = l j := Classical.byContradiction fun hne => hji (he j hj i hi hne hi')
      simp [eq]
  · push Not at h
    rw [Finset.sum_eq_zero (fun i hi => by rw [h i hi]; ring)]
    decide

theorem energy {α : Type} (V : Finset α) (B : α → ℤ) (h : ∀ i ∈ V, |B i| ≤ 1) :
    (∑ i ∈ V, B i ^ 2) ≤ (V.card : ℤ) := by
  calc
    _ ≤ ∑ _i ∈ V, (1:ℤ) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := h i hi
      rw [abs_le] at hi'
      nlinarith
    _ = _ := by simp

theorem change {α : Type} (V : Finset α) (A B : α → ℤ)
    (ha : ∀ i ∈ V, |A i| ≤ 2) (hb : ∀ i ∈ V, |B i| ≤ 1) :
    |∑ i ∈ V, A i*B i| ≤ 2*(V.card : ℤ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ V, (2:ℤ) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul]
      simpa using mul_le_mul (ha i hi) (hb i hi) (abs_nonneg _) (by decide : (0:ℤ) ≤ 2)
    _ = _ := by simp [mul_comm]

theorem transfer (L W G D : ℤ) (h : |L-W| ≤ 4*D) (hc : |W-G| ≤ 2*D) :
    |L-G| ≤ 6*D := by
  rw [abs_le] at h hc ⊢
  omega

theorem joint {α β : Type} (V : Finset α) (I : Finset β) (s : β → ℤ)
    (l u : α → β → ℤ) (A B : α → ℤ) (L W G : ℤ)
    (hz : ∑ i ∈ I, s i = 0) (hs : ∀ i ∈ I, |s i| ≤ 1)
    (hd : ∀ a ∈ V, ∀ i ∈ I, |u a i-l a i| ≤ 1)
    (he : ∀ a ∈ V, ∀ i ∈ I, ∀ j ∈ I, u a i ≠ l a i → u a j ≠ l a j → i = j)
    (hb : ∀ a ∈ V, B a = ∑ i ∈ I, s i*((2-l a i)+(1+u a i)))
    (ha : ∀ a ∈ V, |A a| ≤ 2) (hw : W-G = ∑ a ∈ V, A a*B a)
    (hl : |L-W| ≤ 4*(V.card : ℤ)) :
    (∑ a ∈ V, B a ^ 2) ≤ (V.card : ℤ) ∧ |L-G| ≤ 6*(V.card : ℤ) := by
  have h : ∀ a ∈ V, |B a| ≤ 1 := by
    intro a h
    rw [hb a h, row I s (l a) (u a) hz]
    exact sync I s _ _ hs (hd a h) (he a h)
  exact ⟨energy V B h, transfer L W G _ hl (by rw [hw]; exact change V A B ha h)⟩

theorem plateau {α : Type} (V J : Finset α) (B : α → ℤ) (h : ℤ)
    (hj : J ⊆ V) (hb : ∀ a ∈ J, B a = -h) :
    (J.card : ℤ)*h^2 ≤ ∑ a ∈ V, B a ^ 2 := by
  calc
    _ = ∑ _a ∈ J, h^2 := by simp
    _ = ∑ a ∈ J, B a ^ 2 := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hb a ha]; ring
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hj (fun i _ _ => sq_nonneg _)

end TwinRise
#print axioms TwinRise.plateau
#print axioms TwinRise.joint
#print axioms TwinRise.low
#print axioms TwinRise.high
#print axioms TwinRise.scale
#print axioms TwinRise.row
#print axioms TwinRise.separate
#print axioms TwinRise.sync
#print axioms TwinRise.energy
#print axioms TwinRise.change
#print axioms TwinRise.transfer
