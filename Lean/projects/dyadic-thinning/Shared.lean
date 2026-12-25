import Overlap
open Finset
namespace WindCap.Gram
open WindCap.Family
variable {n : ℕ} (a b c : Blocks n)
def W := ∑ i, (∑ j, |signed a b c i j|)^2
def Y := ∑ i, (total a i + total b i + total c i)^2
def P (m : ℕ) := ∑ j, ∑ k, cost a b c m j k
theorem finest : 2 * P a b c 36 = Y a b c + W a b c := by
  have e (j k : Fin n) : 2 * cost a b c 36 j k = entry a b c j k +
      ∑ i, |signed a b c i j| * |signed a b c i k| := by
    have f : cost a b c 36 j k = ∑ r : Fin 36, max (part a b c 36 r.val j k) 0 :=
      (Fin.sum_univ_eq_sum_range (fun r => max (part a b c 36 r j k) 0) 36).symm
    rw [f, mul_sum]
    unfold entry
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro r _
    have g : part a b c 36 r.val j k = signed a b c r j * signed a b c r k := by
      unfold part
      simp [Nat.mod_eq_of_lt (Fin.isLt _), Fin.val_inj]
    rw [g, ← abs_mul]
    rcases le_total 0 (signed a b c r j * signed a b c r k) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, two_mul]
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  unfold P Y
  rw [identity]
  simp only [mul_sum, e, sum_add_distrib]
  congr 1
  simp only [W, sq, sum_mul, mul_sum]
  conv_lhs =>
    arg 2
    ext j
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact sum_comm
theorem widthTransfer {m : ℕ} (hm : 0 < m) (hd : m ∣ 36) :
    P a b c m ≤ W a b c := by
  have u : P a b c m ≤ P a b c 36 :=
    sum_le_sum fun j _ => sum_le_sum fun k _ => refine a b c hm (by decide) hd j k
  have v : Y a b c ≤ P a b c 36 := positiveBudget a b c _
    (sum_le_sum fun j _ => sum_le_sum fun k _ => merge a b c (by decide : 0 < 36) j k)
  have := finest a b c
  omega
theorem fifth (x : ℤ) (h : 3 * W a b c ≤ x) (h' : 15 * Y a b c ≤ x) :
    5 * (∑ j, ∑ k, max (entry a b c j k) 0) ≤ x := by
  have v : (∑ j, ∑ k, max (entry a b c j k) 0) ≤ P a b c 36 :=
    sum_le_sum fun j _ => sum_le_sum fun k _ => merge a b c (by decide : 0 < 36) j k
  have := finest a b c
  omega
#print axioms finest
#print axioms widthTransfer
#print axioms fifth
end WindCap.Gram
