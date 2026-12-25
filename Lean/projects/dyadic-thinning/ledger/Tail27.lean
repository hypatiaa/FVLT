import Diagonal27
open Finset ArithmeticFunction Disp23 Disp24 Disp26
namespace Disp27
theorem firstColumn (X D : ℕ) (R : Finset ℕ) (hd : 1 ≤ D) :
    ∑ r ∈ R, raw X r 1 ^ 2 ≤ diag X D R := by
  apply sum_le_sum
  intro r _
  have h := single_le_sum (f:=fun d => binVal X r d ^ 2)
    (fun _ _ => sq_nonneg _) (mem_Icc.mpr ⟨le_refl 1,hd⟩)
  simpa [binVal] using h
theorem diagTail (X H D T : ℕ) (hh : 0 < H) (ht : 0 < T) (hb : T ≤ D) :
    (diag X D (shifts H):ℝ) ≤ (diag X T (shifts H):ℝ) + 2*H*(X:ℝ)^2/T^2 := by
  have eq : Icc 1 D = Icc 1 T ∪ Ioc T D := by ext; simp; omega
  have dis : Disjoint (Icc 1 T) (Ioc T D) := by
    rw [disjoint_left]; intro d h g; exact (mem_Ioc.mp g).1.not_ge (mem_Icc.mp h).2
  unfold diag
  simp only [eq,sum_union dis,sum_add_distrib,Int.cast_add]
  apply add_le_add_right
  push_cast
  rw [sum_comm]
  have aux (d r : ℕ) : (binVal X r d : ℝ)^2 = spill X r d := by
    unfold spill binVal; split <;> simp
  simp_rw [aux]

  calc
    _ ≤ ∑ d ∈ Ioc T D, (2*(H:ℝ)*X^2/T)*(1/(d:ℝ)^2) := by
      apply sum_le_sum
      intro d h
      have a := (mem_Ioc.mp h).1
      have p := ht.trans a
      apply (column X H d hh p).trans
      have b := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*(H:ℝ))
        (by positivity : (0:ℝ)<T) (by exact_mod_cast a.le : (T:ℝ) ≤ d)
      exact (mul_le_mul_of_nonneg_right b (sq_nonneg _)).trans (le_of_eq (by ring))
    _ ≤ _ := by
      rw [← mul_sum]
      have z := (telescoping T _ ht hb).trans (sub_le_self _ (by positivity))
      exact (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 2*(H:ℝ)*X^2/T)).trans (le_of_eq (by ring))
#print axioms firstColumn
#print axioms diagTail
end Disp27
