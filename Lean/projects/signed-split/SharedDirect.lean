import Init
theorem sharedParity (g a b : Nat) (l r : Int) :
    (l * (-1:Int)^(g+a)) * (r * (-1:Int)^(g+b)) =
    (l*r) * (-1:Int)^(a+b) := by
  have h : (-1:Int)^(g+a) * (-1:Int)^(g+b) = (-1:Int)^(a+b) := by
    rw [← Int.pow_add, show g+a+(g+b) = 2*g+(a+b) by omega, Int.pow_add, Int.pow_mul]
    simp [Int.one_pow]
  rw [← h]
  simp [Int.mul_comm, Int.mul_assoc, Int.mul_left_comm]
#print axioms sharedParity
