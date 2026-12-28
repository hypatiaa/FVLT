import Wheel57
open Finset ArithmeticFunction Wheel57
namespace Order58
noncomputable section
variable (g : ℕ → ℤ)
def ord (W n : ℕ) := n / n.gcd W
def readout (W x : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ n ∈ Ioc 0 x, moebius n * g n * f (ord W n)
def rough (d W x : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ n ∈ Ioc 0 x, w W n * g (n*d) * f n

theorem single (W n : ℕ) (hw : W ≠ 0) (hn : 0 < n) (f : ℕ → ℤ) :
    moebius n * g n * f (ord W n) =
    ∑ d ∈ W.divisors, moebius d * (if d ∣ n then w W (n/d) * g (n/d*d) * f (n/d) else 0) := by
  conv_lhs => lhs; rw [← local_echo W n hw hn]
  rw [sum_mul,sum_mul]
  apply sum_congr rfl
  intro d hd
  by_cases h : d ∣ n
  · by_cases hc : (n/d).Coprime W
    · rw [ord, unique_echo W n d (Nat.mem_divisors.mp hd).1 h hc, ite_eq_left h,
        ite_eq_left h, Nat.div_mul_cancel h]
      ring
    · simp [w,h,hc]
  · simp [h]

lemma delta (W x d : ℕ) (f : ℕ → ℤ) :
    rough g d W ((x+1)/d) f - rough g d W (x/d) f =
      if d ∣ x+1 then w W ((x+1)/d) * g ((x+1)/d*d) * f ((x+1)/d) else 0 := by
  by_cases h : d ∣ x+1
  · rw [ite_eq_left h, Nat.succ_div_of_dvd h]
    unfold rough
    rw [sum_Ioc_succ_top (Nat.zero_le _)]
    omega
  · rw [ite_eq_right h, Nat.succ_div_of_not_dvd h, sub_self]

theorem resolution (W x : ℕ) (hw : W ≠ 0) (f : ℕ → ℤ) :
    readout g W x f = ∑ d ∈ W.divisors, moebius d * rough g d W (x/d) f := by
  induction x with
  | zero => simp [readout,rough]
  | succ x ih =>
    unfold readout at *
    rw [sum_Ioc_succ_top (Nat.zero_le _), ih, add_comm,
      ← eq_sub_iff_add_eq, ← sum_sub_distrib]
    simp_rw [← mul_sub, delta]
    exact single g W _ hw (Nat.succ_pos _) f

def pick (m n : ℕ) : ℤ := if n=m then 1 else 0
lemma select (d W x m : ℕ) (hm : 0 < m) :
    rough g d W x (pick m) = if m ≤ x then w W m * g (m*d) else 0 := by
  simp [rough,pick, sum_ite_eq', hm]

theorem fibre (W x m : ℕ) (hw : W ≠ 0) (hm : 0 < m) :
    readout g W x (pick m) =
    w W m * ∑ d ∈ W.divisors with m*d ≤ x, moebius d * g (m*d) := by
  rw [resolution g W x hw, sum_filter, mul_sum]
  apply sum_congr rfl
  intro d hd
  simp only [select g d W _ m hm, Nat.le_div_iff_mul_le (Nat.pos_of_mem_divisors hd)]
  split <;> ring

theorem band (y x m : ℕ) (hm : 0 < m) :
    readout g y.factorial x (pick m) - readout g y.factorial (x/2) (pick m) =
      w y.factorial m * ∑ d ∈ y.factorial.divisors with x/2 < m*d ∧ m*d ≤ x,
        moebius d * g (m*d) := by
  have hw := Nat.factorial_ne_zero y
  rw [fibre g _ _ _ hw hm, fibre g _ _ _ hw hm, ← mul_sub]
  congr 1
  rw [sum_filter,sum_filter,sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  split_ifs <;> omega
#print axioms resolution
#print axioms fibre
#print axioms band
end
end Order58
