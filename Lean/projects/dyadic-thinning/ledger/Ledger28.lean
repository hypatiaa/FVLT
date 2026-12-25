import Merge28
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
open Finset ArithmeticFunction
namespace Paths28

def active (X : ℕ) := ((Ioc (X/2) X).filter (fun n => n.Coprime 6)).filter Squarefree

theorem bandSum (X : ℕ) :
    ∑ n ∈ Ioc (X/2) X, Disp23.c n = ∑ n ∈ active X, moebius n := by
  unfold active Disp23.c
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases h : Squarefree n
  · simp [h]
  · simp [h,moebius_eq_zero_of_not_squarefree h]

theorem adjacent (X a b : ℕ) (ha : a ∈ active X) (hb : b ∈ active X)
    (h : cardFactors b = cardFactors a + 1) : moebius b = -moebius a := by
  rw [moebius_apply_of_squarefree (mem_filter.mp hb).2,
    moebius_apply_of_squarefree (mem_filter.mp ha).2,h,pow_succ]
  ring

theorem ledger (X : ℕ) (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : s ⊆ active X) (ht : s.image f ⊆ active X) (hi : Set.InjOn f ↑s)
    (hd : Disjoint s (s.image f))
    (he : ∀ n ∈ s, cardFactors (f n) = cardFactors n + 1) :
    ∑ n ∈ Ioc (X/2) X, Disp23.c n =
      ∑ n ∈ active X \ (s ∪ s.image f), moebius n := by
  rw [bandSum, ← sum_sdiff (union_subset hs ht),sum_union hd,sum_image hi,
    ← sum_add_distrib (s:=s)]
  have z : (∑ n ∈ s, (moebius n + moebius (f n))) = 0 := by
    apply sum_eq_zero
    intro n hn
    rw [adjacent X n (f n) (hs hn) (ht (mem_image_of_mem f hn)) (he n hn)]
    simp
  rw [z,add_zero]

theorem shapeAlone (n : ℕ) :
    slope (3*n) [n] ∧
    |((3*n:ℕ):ℤ) - alt [n] - alt [n]| = (n:ℤ) := by
  simp [slope,alt,abs_eq_max_neg]
  <;> omega
#print axioms bandSum
#print axioms adjacent
#print axioms ledger
#print axioms shapeAlone
end Paths28
