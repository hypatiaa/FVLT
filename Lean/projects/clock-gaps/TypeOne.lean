import Mathlib
open Finset
namespace TypeOne
set_option maxHeartbeats 1000000
noncomputable def mult (a L r : ℕ) : ℝ := ↑((a+L)/r) - (↑(a/r):ℝ)
noncomputable def count (a L r : ℕ) : ℝ :=
  mult a L r - mult a L (2*r) - mult a L (3*r) + mult a L (6*r)

theorem unit (a L r : ℕ) (hr : 0 < r) :
    |mult a L r - L/(r:ℝ)| ≤ 1 := by
  have fl (x : ℕ) : (↑(x/r):ℝ)*r ≤ x ∧ (x:ℝ) < (↑(x/r)+1:ℝ)*r := by
    exact_mod_cast And.intro (Nat.div_mul_le_self x r)
      ((Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self (x/r)))
  have rp : (0:ℝ)<r := by exact_mod_cast hr
  obtain ⟨a1,a2⟩ := fl a
  obtain ⟨b1,b2⟩ := fl (a+L)
  rw [Nat.cast_add] at b1 b2
  unfold mult
  apply abs_le.mpr
  constructor <;> field_simp <;> linarith

theorem sieve (a L r : ℕ) (hr : 0 < r) :
    |count a L r - L/(3*(r:ℝ))| ≤ 4 := by
  have h := abs_le.mp (unit a L r hr)
  have i := abs_le.mp (unit a L (2*r) (by positivity))
  have j := abs_le.mp (unit a L (3*r) (by positivity))
  have k := abs_le.mp (unit a L (6*r) (by positivity))
  push_cast at i j k
  have eq : (L:ℝ)/(3*r) = (L:ℝ)/r - L/(2*(r:ℝ)) - L/(3*(r:ℝ)) + L/(6*(r:ℝ)) := by
    have : (0:ℝ)<r := by exact_mod_cast hr
    field_simp
    ring
  rw [eq,count]
  apply abs_le.mpr
  constructor <;> linarith

theorem centered (a L : ℕ) (s : Finset (ℕ × ℕ))
    (hp : ∀ p ∈ s, 0 < p.1*p.2) (w : ℕ × ℕ → ℝ) (hw : ∀ p ∈ s, |w p| ≤ 1) :
    |(∑ p ∈ s, w p * count a L (p.1*p.2)) -
      ∑ p ∈ s, w p * (L/(3*(↑(p.1*p.2):ℝ)))| ≤ 4*s.card := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ s, (4:ℝ) := by
      refine sum_le_sum fun p h => ?_
      rw [← mul_sub, abs_mul]
      simpa using mul_le_mul (hw p h) (sieve a L _ (hp p h)) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    _ = _ := by simp [mul_comm]
#print axioms centered

theorem centeredEnergy (starts : Finset ℕ) (L : ℕ) (s : Finset (ℕ × ℕ))
    (hp : ∀ p ∈ s, 0 < p.1*p.2) (w : ℕ × ℕ → ℝ) (hw : ∀ p ∈ s, |w p| ≤ 1) :
    (∑ a ∈ starts, ((∑ p ∈ s, w p * count a L (p.1*p.2)) -
      ∑ p ∈ s, w p * (L/(3*(↑(p.1*p.2):ℝ))))^2) ≤ starts.card*(4*(s.card:ℝ))^2 := by
  calc
    _ ≤ ∑ _a ∈ starts, (4*(s.card:ℝ))^2 := by
      refine sum_le_sum fun a _ => ?_
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (centered a L s hp w hw) 2
    _ = _ := by simp
#print axioms centeredEnergy
end TypeOne
