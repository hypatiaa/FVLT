import Init

theorem orderThree : 4005^2 % 44161 = 9582 ∧ 4005^3 % 44161 = 1 ∧
    Nat.gcd (4005-1) 44161 = 13 := by decide +kernel

theorem commonShift (y : Nat) :
    ∀ a ∈ ([1,4005,9582] : List Nat),
      (a*(y+3397)) % 44161 = (a*y+3397) % 44161 := by
  intro a h
  simp at h
  rcases h with rfl|rfl|rfl <;> rw [Nat.mul_add] <;> omega

theorem noOpposite : ∀ i : Fin 28,
    8^i.val % 19565 ≠ 19564 ∧ (8^i.val % 19565) % 7 = 1 := by decide +kernel

theorem orderTwentyEight : 8^28 % 19565 = 1 ∧ 8^14 % 19565 = 11439 ∧
    (∀ i : Fin 27, 8^(i.val+1) % 19565 ≠ 1) := by decide +kernel

#print axioms orderThree
#print axioms commonShift
#print axioms noOpposite
#print axioms orderTwentyEight
