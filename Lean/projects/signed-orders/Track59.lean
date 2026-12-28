import Wilson59
open Family58 Order58 ArithmeticFunction
namespace Track59
noncomputable section
theorem shared {y : ℕ} (hy : 17 ≤ y) :
    y.factorial * 15785 = y.factorial * 9061 +
      (4 * (y.factorial / (221 * 385))) * (9061 * 15785) := by
  have h : 221*385 ∣ y.factorial :=
    (show 221*385 ∣ Nat.factorial 17 by decide).trans (Nat.factorial_dvd_factorial hy)
  have e := Nat.div_mul_cancel h
  generalize y.factorial / (221 * 385) = a at *
  conv_lhs => lhs; rw [← e]
  conv_rhs => lhs; lhs; rw [← e]
  ring

theorem same_position :
    ∀ y ∈ Finset.Icc (17:ℕ) 40,
    ord y.factorial 9061 = 41 ∧ ord y.factorial 15785 = 41 ∧
    pos y.factorial 9061 = pos y.factorial 15785 := by
  unfold pos ord
  decide

theorem first_position :
    pos (Nat.factorial 17) 9061 = 12 ∧ pos (Nat.factorial 17) 15785 = 12 := by
  unfold pos ord
  decide
#print axioms shared
#print axioms same_position
#print axioms first_position
end
end Track59
