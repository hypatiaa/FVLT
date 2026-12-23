import Init
theorem transportCost (p n : Int) :
    (p+n)*(p+n) = (p-n)*(p-n) + 4*p*n := by
  simp [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.two_mul]
  rw [Int.mul_comm n p]
  omega

