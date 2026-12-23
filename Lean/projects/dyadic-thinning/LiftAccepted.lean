import Init
theorem liftGap (a b : Int) :
    (a+b)*(a+b) - (a-b)*(a-b) = 4*a*b := by
  simp [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.two_mul]
  rw [Int.mul_comm b a]
  omega

