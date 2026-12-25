import Weighted
open Finset
namespace WindCap.Vernier
open Weighted
variable {ι : Type} [DecidableEq ι]

theorem seed (A D : Finset ι) (v : ι → ℤ)
    (a : A.card = 31) (b : D.card = 31)
    (ha : ∀ i ∈ A, v i = 17) (hb : ∀ i ∈ D, v i = 18) :
    covers (A ∪ D) v 527 558 := by
  intro t lo hi
  obtain ⟨s,hs,cs⟩ := exists_subset_card_eq (s := A)
    (show (558-t).toNat ≤ A.card by omega)
  obtain ⟨r,hr,cr⟩ := exists_subset_card_eq (s := D)
    (show (t-527).toNat ≤ D.card by omega)
  have h : Disjoint s r := disjoint_left.mpr fun i x y => by
    have := ha i (hs x)
    have := hb i (hr y)
    omega
  refine ⟨s ∪ r, union_subset_union hs hr, ?_⟩
  rw [sum_union h, sum_congr (s₁ := s) rfl (fun i hi => ha i (hs hi)),
    sum_congr (s₁ := r) rfl (fun i hi => hb i (hr hi))]
  simp only [sum_const, nsmul_eq_mul, cs, cr]
  omega

theorem absorb (A D R : Finset ι) (v : ι → ℤ)
    (a : A.card = 31) (b : D.card = 31)
    (ha : ∀ i ∈ A, v i = 17) (hb : ∀ i ∈ D, v i = 18)
    (dis : Disjoint (A ∪ D) R) (sm : ∀ i ∈ R, |v i| ≤ 32)
    (B P M : ℤ) (pos : P = 1085 + ∑ i ∈ R, max (v i) 0)
    (neg : -M = ∑ i ∈ R, min (v i) 0)
    (lo : -M + 527 ≤ -B) (hi : -B ≤ P - 527) :
    ∃ s ⊆ A ∪ D ∪ R, B + ∑ i ∈ s, v i = 0 := by
  obtain ⟨s,hs,e⟩ := fill _ _ _ _ (seed A D v a b ha hb) (by decide) R dis sm
    (-B) (by omega) (by omega)
  exact ⟨s,hs,by omega⟩

theorem remainder {V : Type} [AddCommGroup V] (L T : Finset ι)
    (v : ι → V) (B light : V) (sub : T ⊆ L)
    (closed : B + ∑ i ∈ T, v i = 0) :
    (∑ i ∈ L \ T, v i) + light = B + (∑ i ∈ L, v i) + light := by
  conv_rhs => rw [← sum_sdiff sub (f := v)]
  rw [add_comm (∑ i ∈ L \ T, v i) (∑ i ∈ T, v i), ← add_assoc, closed, zero_add]
#print axioms seed
#print axioms absorb
#print axioms remainder
end WindCap.Vernier
namespace WindCap.Vernier
open Finset
theorem budgetIff {ι V : Type} [DecidableEq ι] [NormedAddCommGroup V]
    (L T : Finset ι) (v : ι → V) (B light : V) (x : ℝ)
    (sub : T ⊆ L) (closed : B + ∑ i ∈ T, v i = 0) :
    ‖(∑ i ∈ L \ T, v i) + light‖ ^ 2 ≤ x ↔
    ‖B + (∑ i ∈ L, v i) + light‖ ^ 2 ≤ x := by
  rw [remainder L T v B light sub closed]
theorem roomWithoutBound (m : ℕ) :
    ∃ P M B : ℤ, -M + 527 + m < -B ∧ -B + m < P - 527 ∧
      (m:ℤ) < |B + P - M| := by
  refine ⟨1085*((m:ℤ)+2), 1085, -(m:ℤ)-1000, ?_, ?_, ?_⟩
  · omega
  · omega
  · exact lt_of_lt_of_le (by omega) (le_abs_self _)
#print axioms budgetIff
#print axioms roomWithoutBound
end WindCap.Vernier
