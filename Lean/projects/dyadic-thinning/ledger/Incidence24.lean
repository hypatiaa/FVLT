import Primitive23
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta
namespace Disp24
theorem indicator (a b L : ℕ) (ha : 0 < a) (hb : 0 < b) (h : a ≤ L) :
    (∑ d ∈ Icc 1 L, if d ∣ a ∧ d ∣ b then moebius d else 0) =
    if a.Coprime b then (1:ℤ) else 0 := by
  have e : (Icc 1 L).filter (fun d => d ∣ a ∧ d ∣ b) = (a.gcd b).divisors := by
    ext d
    rw [mem_filter,mem_Icc,Nat.mem_divisors,Nat.dvd_gcd_iff]
    exact ⟨fun z => ⟨z.2,(Nat.gcd_pos_of_pos_left b ha).ne'⟩,
      fun z => ⟨⟨Nat.pos_of_dvd_of_pos z.1.1 ha,(Nat.le_of_dvd ha z.1.1).trans h⟩,z.1⟩⟩
  rw [← sum_filter,e,← coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]
def bin (s : Finset ℕ) (u : ℕ → ℕ) (w : ℕ → ℤ) (d : ℕ) :=
  ∑ i ∈ s, if d ∣ u i then w i else 0
theorem incidence (s : Finset ℕ) (u : ℕ → ℕ) (w : ℕ → ℤ) (L : ℕ)
    (h : ∀ i ∈ s, 0 < u i ∧ u i ≤ L) :
    (∑ d ∈ Icc 1 L, moebius d * bin s u w d ^ 2) =
    ∑ i ∈ s, ∑ j ∈ s, if (u i).Coprime (u j) then w i * w j else 0 := by
  unfold bin
  simp only [sq, sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have t := congrArg (fun z : ℤ => z * (w i * w j)) (indicator _ _ L (h i hi).1 (h j hj).1 (h i hi).2)
  simp only [sum_mul] at t
  refine Eq.trans ?_ (t.trans ?_)
  · apply sum_congr rfl
    intro d _
    split_ifs <;> grind
  · split <;> simp
#print axioms indicator
#print axioms incidence
end Disp24
