import Gram
open Finset
namespace WindCap.Gram
open WindCap.Family
variable {n : ℕ} (a b c : Blocks n)
def part (m r : ℕ) (j k : Fin n) : ℤ :=
  ∑ i : Fin 36, if i.val % m = r then signed a b c i j * signed a b c i k else 0
def cost (m : ℕ) (j k : Fin n) : ℤ :=
  ∑ r ∈ range m, max (part a b c m r j k) 0
theorem merge {m : ℕ} (hm : 0 < m) (j k : Fin n) :
    max (entry a b c j k) 0 ≤ cost a b c m j k := by
  apply max_le
  · have e : entry a b c j k = ∑ r ∈ range m, part a b c m r j k := by
      unfold part
      rw [sum_comm]
      simp [entry, Nat.mod_lt _ hm]
    rw [e]
    exact sum_le_sum fun _ _ => le_max_left _ _
  · exact sum_nonneg fun _ _ => le_max_right _ _
theorem refine {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (h : m ∣ d) (j k : Fin n) :
    cost a b c m j k ≤ cost a b c d j k := by
  let f := fun r s : ℕ => if s % m = r then max (part a b c d s j k) 0 else 0
  have eq : cost a b c d j k = ∑ r ∈ range m, ∑ s ∈ range d, f r s := by
    rw [sum_comm]
    simp [f, cost, Nat.mod_lt _ hm]
  rw [eq]
  apply sum_le_sum
  intro r _
  apply max_le
  · have e : part a b c m r j k = ∑ s ∈ range d,
        if s % m = r then part a b c d s j k else 0 := by
      unfold part
      simp only [ite_sum_zero]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_eq_single (i.val % d)]
      · simp [Nat.mod_mod_of_dvd _ h]
      · intro t _ ht
        simp [Ne.symm ht]
      · simp [Nat.mod_lt _ hd]
    rw [e]
    apply sum_le_sum
    intro s _
    unfold f
    split <;> simp
  · apply sum_nonneg
    intro s _
    unfold f
    split <;> simp
theorem both (x : ℤ)
    (h : (∑ j, ∑ k, min (cost a b c 9 j k) (cost a b c 12 j k)) ≤ x) :
    (∑ i, (total a i + total b i + total c i)^2) ≤ x :=
  positiveBudget a b c x ((sum_le_sum fun j _ => sum_le_sum fun k _ =>
    le_min (merge a b c (by decide : 0 < 9) j k)
           (merge a b c (by decide : 0 < 12) j k)).trans h)
#print axioms merge
#print axioms refine
#print axioms both
end WindCap.Gram
