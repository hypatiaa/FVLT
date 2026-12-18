import Mathlib

open scoped BigOperators

namespace DyadicNormLift

/-- The sum of the split dyadic norm on `k` pairs of coordinates. -/
def splitForm {k : ℕ} (x : (Fin k ⊕ Fin k) → ℕ) : ℕ :=
  ∑ i : Fin k, x (Sum.inl i) * x (Sum.inr i)

/-- The sum of the unramified dyadic norm on `k` pairs of coordinates. -/
def unramifiedForm {k : ℕ} (x : (Fin k ⊕ Fin k) → ℕ) : ℕ :=
  ∑ i : Fin k, (x (Sum.inl i) ^ 2 + x (Sum.inl i) * x (Sum.inr i) + x (Sum.inr i) ^ 2)

/-- The coefficients of the term linear in a displacement of the split form. -/
def splitCoeff {k : ℕ} (x : (Fin k ⊕ Fin k) → ℕ) : (Fin k ⊕ Fin k) → ℕ :=
  Sum.elim (fun i => x (Sum.inr i)) (fun i => x (Sum.inl i))

/-- The coefficients of the term linear in a displacement of the unramified form. -/
def unramifiedCoeff {k : ℕ} (x : (Fin k ⊕ Fin k) → ℕ) : (Fin k ⊕ Fin k) → ℕ :=
  Sum.elim (fun i => 2 * x (Sum.inl i) + x (Sum.inr i))
    (fun i => x (Sum.inl i) + 2 * x (Sum.inr i))

theorem split_expansion {k : ℕ} (x d : (Fin k ⊕ Fin k) → ℕ) (m : ℕ) :
    splitForm (fun i => x i + m * d i) =
      splitForm x + m * (∑ i, splitCoeff x i * d i) + m ^ 2 * splitForm d := by
  have hlinear : (∑ i, splitCoeff x i * d i) =
      ∑ i : Fin k, (x (Sum.inr i) * d (Sum.inl i) + x (Sum.inl i) * d (Sum.inr i)) := by
    rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
    rfl
  rw [hlinear]
  unfold splitForm
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem unramified_expansion {k : ℕ} (x d : (Fin k ⊕ Fin k) → ℕ) (m : ℕ) :
    unramifiedForm (fun i => x i + m * d i) =
      unramifiedForm x + m * (∑ i, unramifiedCoeff x i * d i) +
        m ^ 2 * unramifiedForm d := by
  have hlinear : (∑ i, unramifiedCoeff x i * d i) =
      ∑ i : Fin k, ((2 * x (Sum.inl i) + x (Sum.inr i)) * d (Sum.inl i) +
        (x (Sum.inl i) + 2 * x (Sum.inr i)) * d (Sum.inr i)) := by
    rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
    rfl
  rw [hlinear]
  unfold unramifiedForm
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem sum_mod_two_zero {k : ℕ} (f : Fin k → ℕ)
    (hf : ∀ i, f i % 2 = 0) : (∑ i, f i) % 2 = 0 := by
  classical
  have sum_zero (s : Finset (Fin k)) : (s.sum f) % 2 = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi hs =>
      rw [Finset.sum_insert hi, Nat.add_mod, hf i, hs]
  exact sum_zero Finset.univ

theorem split_regular {k : ℕ} (x : (Fin k ⊕ Fin k) → ℕ)
    (h : splitForm x % 2 = 1) : ∃ i, splitCoeff x i % 2 = 1 := by
  by_contra hnone
  have hy (i : Fin k) : x (Sum.inr i) % 2 = 0 := by
    have hne : x (Sum.inr i) % 2 ≠ 1 := fun hi => hnone ⟨Sum.inl i, hi⟩
    omega
  have heven : splitForm x % 2 = 0 := by
    unfold splitForm
    apply sum_mod_two_zero
    intro i
    rw [Nat.mul_mod, hy i, Nat.mul_zero]
  omega

theorem unramified_regular {k : ℕ} (x : (Fin k ⊕ Fin k) → ℕ)
    (h : unramifiedForm x % 2 = 1) : ∃ i, unramifiedCoeff x i % 2 = 1 := by
  by_contra hnone
  have hcoeff (i : Fin k ⊕ Fin k) : unramifiedCoeff x i % 2 = 0 := by
    have hne : unramifiedCoeff x i % 2 ≠ 1 := fun hi => hnone ⟨i, hi⟩
    omega
  have hx (i : Fin k) : x (Sum.inl i) % 2 = 0 := by
    have hi := hcoeff (Sum.inr i)
    change (x (Sum.inl i) + 2 * x (Sum.inr i)) % 2 = 0 at hi
    omega
  have hy (i : Fin k) : x (Sum.inr i) % 2 = 0 := by
    have hi := hcoeff (Sum.inl i)
    change (2 * x (Sum.inl i) + x (Sum.inr i)) % 2 = 0 at hi
    omega
  have heven : unramifiedForm x % 2 = 0 := by
    unfold unramifiedForm
    apply sum_mod_two_zero
    intro i
    have hxx : (x (Sum.inl i) ^ 2) % 2 = 0 := by
      rw [pow_two, Nat.mul_mod, hx i]
    have hxy : (x (Sum.inl i) * x (Sum.inr i)) % 2 = 0 := by
      rw [Nat.mul_mod, hx i, Nat.zero_mul]
    have hyy : (x (Sum.inr i) ^ 2) % 2 = 0 := by
      rw [pow_two, Nat.mul_mod, hy i]
    have hleft : (x (Sum.inl i) ^ 2 + x (Sum.inl i) * x (Sum.inr i)) % 2 = 0 := by
      rw [Nat.add_mod, hxx, hxy]
    rw [Nat.add_mod, hleft, hyy]
  omega

end DyadicNormLift

#print axioms DyadicNormLift.split_expansion
#print axioms DyadicNormLift.unramified_expansion
#print axioms DyadicNormLift.split_regular
#print axioms DyadicNormLift.unramified_regular
