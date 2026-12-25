import Vernier
open Finset
namespace WindCap.Duet
theorem reserve (load free total : ℕ) :
    Nonempty (Fin load ↪ (Fin (total-free) × Fin (total-free))) ↔
    load ≤ (total-free)^2 := by
  rw [Function.Embedding.nonempty_iff_card_le]
  simp [sq]

theorem afterPayment {ι : Type} [DecidableEq ι] (A D R paid : Finset ι) (v : ι → ℤ)
    (a : A.card = 31) (b : D.card = 31)
    (ha : ∀ i ∈ A, v i = 17) (hb : ∀ i ∈ D, v i = 18)
    (dis : Disjoint (A ∪ D) R) (sm : ∀ i ∈ R, |v i| ≤ 32)
    (keep : Disjoint (A ∪ D ∪ R) paid)
    (B P M : ℤ) (pos : P = 1085 + ∑ i ∈ R, max (v i) 0)
    (neg : -M = ∑ i ∈ R, min (v i) 0)
    (lo : -M + 527 ≤ -B) (hi : -B ≤ P - 527) :
    ∃ s ⊆ A ∪ D ∪ R, Disjoint s paid ∧ B + ∑ i ∈ s, v i = 0 := by
  obtain ⟨s,hs,h⟩ := Vernier.absorb A D R v a b ha hb dis sm B P M pos neg lo hi
  exact ⟨s,hs,keep.mono_left hs,h⟩

def diag (b l t : Fin 36 → ℤ) := ∑ i, (b i ^ 2 + l i ^ 2 + t i ^ 2)
def cross (b l t : Fin 36 → ℤ) := ∑ i, 2*(b i*l i + b i*t i + l i*t i)
theorem energy (b l t : Fin 36 → ℤ) :
    ∑ i, (b i+l i+t i)^2 = diag b l t + cross b l t := by
  unfold diag cross
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intros
  ring
theorem budget (b l t : Fin 36 → ℤ) (x : ℤ) :
    (∑ i, (b i+l i+t i)^2) ≤ x ↔ cross b l t ≤ x - diag b l t := by
  rw [energy]
  omega
#print axioms reserve
#print axioms afterPayment
#print axioms energy
#print axioms budget
end WindCap.Duet
namespace WindCap.Duet
open Finset
def envelope (b l t : Fin 36 → ℤ) :=
  ∑ i, (|b i| + |l i| + |t i|)^2
theorem robust (b l t : Fin 36 → ℤ) :
    (∑ i, (b i+l i+t i)^2) ≤ envelope b l t := by
  refine sum_le_sum fun i _ => ?_
  have h : |b i+l i+t i| ≤ |b i| + |l i| + |t i| :=
    le_trans (abs_add_le _ _) (add_le_add_left (abs_add_le _ _) _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2
theorem triple (b l t : Fin 36 → ℤ) :
    envelope b l t ≤ 3 * diag b l t := by
  unfold envelope diag
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  nlinarith [sq_abs (b i),sq_abs (l i),sq_abs (t i),
    sq_nonneg (|b i|-|l i|),sq_nonneg (|b i|-|t i|),sq_nonneg (|t i|-|l i|)]
theorem centered (b l : Fin 36 → ℤ) :
    ∑ i, (36*b i - ∑ j, b j)*(36*l i - ∑ j, l j) =
    36*(36*(∑ i, b i*l i) - (∑ i, b i)*(∑ i, l i)) := by
  simp only [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [Nat.cast_ofNat]
  ring_nf
  rw [← sum_mul]
  ring
#print axioms robust
#print axioms triple
#print axioms centered
end WindCap.Duet
namespace WindCap.Duet
theorem sufficient (b l t : Fin 36 → ℤ) (x : ℤ) (h : 3 * diag b l t ≤ x) :
    (∑ i, (b i+l i+t i)^2) ≤ x :=
  (robust b l t).trans ((triple b l t).trans h)
theorem shortage (s d : ℕ) (hs : s = 20901731) (hd : d = 24004268) :
    d = s + 3102537 ∧ ¬ Nonempty (Fin d ↪ Fin s) := by
  rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin, Fintype.card_fin]
  omega
#print axioms sufficient
#print axioms shortage
end WindCap.Duet
