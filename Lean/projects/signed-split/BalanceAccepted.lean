import Init
theorem balanceCost (p n g : Nat) :
    p + g - n = 0 ↔ g ≤ n ∧ p ≤ n - g := by
  omega

