import Support25
open Finset Disp23 Disp24
namespace Disp25
def stock (X r : ℕ) : ℤ :=
  ∑ i ∈ range (X-X/2-r), if (X/2+1+i).gcd r = 1 then
    |band X i * band X (i+r)| else 0
theorem stockLower (X H : ℕ) :
    (∑ r ∈ shifts H, stock X r)^2 ≤ (H:ℤ)*∑ r ∈ shifts H, stock X r ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq (shifts H) (fun _ => (1:ℤ)) (stock X)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast size H) (by positivity))
theorem obstruction (X H : ℕ) (hh : 0 < H) (a : ℝ) (ha : 0 ≤ a)
    (h : a*X*H ≤ ∑ r ∈ shifts H, (stock X r:ℝ)) :
    a^2*(X:ℝ)^2*H ≤ ∑ r ∈ shifts H, (stock X r:ℝ)^2 := by
  have q := (Int.cast_le (R:=ℝ)).mpr (stockLower X H)
  push_cast at q
  have z := (pow_le_pow_left₀ (by positivity) h 2).trans q
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < H)
  exact (le_of_eq (by ring : (H:ℝ)*(a^2*(X:ℝ)^2*H)=(a*X*H)^2)).trans z
theorem sieveLoss (A B : ℝ) (L : ℕ) (ha : 0 ≤ A) (hb : 0 ≤ B) (hl : 4 ≤ L) :
    (∑ p ∈ Ioc 4 L, (2*B*(A/(p:ℝ)^2+1)+(A/p+1)*(B/p+1))) ≤
    3*A*B/4+(A+B)*(∑ p ∈ Ioc 4 L, 1/(p:ℝ))+(2*B+1)*L := by
  have e : (∑ p ∈ Ioc 4 L, (2*B*(A/(p:ℝ)^2+1)+(A/p+1)*(B/p+1))) =
      3*A*B*(∑ p ∈ Ioc 4 L, 1/(p:ℝ)^2)+(A+B)*(∑ p ∈ Ioc 4 L, 1/(p:ℝ))+
      ((Ioc 4 L).card:ℝ)*(2*B+1) := by
    rw [mul_sum,mul_sum,← sum_add_distrib,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    ring
  rw [e]
  have u := (telescoping 4 L (by decide) hl).trans (sub_le_self _ (by positivity))
  norm_num only [Nat.cast_ofNat] at u
  apply add_le_add
  · have v := mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 3*A*B)
    linarith
  · rw [mul_comm (2*B+1)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show (Ioc 4 L).card ≤ L by rw [Nat.card_Ioc];omega)) (by positivity)
#print axioms stockLower
#print axioms obstruction
#print axioms sieveLoss
end Disp25
