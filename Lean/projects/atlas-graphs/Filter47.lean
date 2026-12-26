import Power46
open Finset PrimePairSwap Boundary45 Dilation46 Power46
namespace Filter47
noncomputable section
def w (d n : ℕ) : ℝ :=
  if Nat.Coprime n d then (ArithmeticFunction.moebius n : ℝ) * chi.val n else 0
def S (d X : ℕ) := ∑ n ∈ Icc 1 X, w d n

theorem original : F = S (30*91*209) := by
  funext X
  apply sum_congr rfl
  intro n _
  by_cases hs : Squarefree n
  · by_cases h : Nat.Coprime n (30*91*209)
    · have h6 : Nat.Coprime n 6 := h.coprime_dvd_right (by decide)
      unfold f ok term w
      rw [ite_eq_left ⟨hs,h⟩,ite_eq_left h6,ite_eq_left h]
    · simp [f,ok,w,h]
  · simp [f,ok,w,hs,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

theorem multiple {p d : ℕ} (hp : Nat.Prime p) (hd : Nat.Coprime p d) (n : ℕ) :
    w d (n*p) = -(chi.val p : ℝ) * w (d*p) n := by
  by_cases h : Nat.Coprime n p
  · have mu := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h
    simp only [w,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,
      mu, ArithmeticFunction.moebius_apply_prime hp,chi.map_mul]
    split_ifs <;> first | solve | push_cast; ring | tauto
  · have hdiv : p ∣ n := by
      by_contra hh
      exact h (hp.coprime_iff_not_dvd.mpr hh).symm
    have ns : ¬ Squarefree (n*p) := by
      intro hs
      exact hp.not_isUnit (hs p (Nat.mul_dvd_mul hdiv (dvd_refl p)))
    simp [w,Nat.coprime_mul_iff_right,h,ArithmeticFunction.moebius_eq_zero_of_not_squarefree ns]

theorem splitPrime {p d : ℕ} (hp : Nat.Prime p) (hd : Nat.Coprime p d) (X : ℕ) :
    S d X = S (d*p) X - (chi.val p : ℝ) * S (d*p) (X/p) := by
  have hrest : S (d*p) X = ∑ n ∈ (Icc 1 X).filter (fun n => ¬ p ∣ n), w d n := by
    rw [sum_filter]; apply sum_congr rfl
    intro n _
    have h : Nat.Coprime n p ↔ ¬ p ∣ n := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    by_cases q : p ∣ n <;> simp [w,Nat.coprime_mul_iff_right,h,q]
  have hmult : ∑ n ∈ (Icc 1 X).filter (fun n => p ∣ n), w d n =
      -(chi.val p : ℝ) * S (d*p) (X/p) := by
    unfold S
    rw [mul_sum]
    symm
    apply sum_bij (fun n _ => n*p)
    · intro n hn
      obtain ⟨lo,hi⟩ := mem_Icc.mp hn
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos lo hp.pos,
        (Nat.le_div_iff_mul_le hp.pos).mp hi⟩, dvd_mul_left _ _⟩
    · intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_right hp.pos h
    · intro b hb
      obtain ⟨hs,hb⟩ := mem_filter.mp hb
      obtain ⟨lo,hi⟩ := mem_Icc.mp hs
      refine ⟨b/p, mem_Icc.mpr ⟨?_,Nat.div_le_div_right hi⟩,Nat.div_mul_cancel hb⟩
      exact (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa using Nat.le_of_dvd lo hb)
    · intro n _
      exact (multiple hp hd n).symm
  have e := sum_filter_add_sum_filter_not (Icc 1 X) (fun n => p ∣ n) (w d)
  rw [hmult,← hrest] at e
  change _ = S d X at e
  rw [← e]; ring
#print axioms original
#print axioms splitPrime
end
end Filter47
