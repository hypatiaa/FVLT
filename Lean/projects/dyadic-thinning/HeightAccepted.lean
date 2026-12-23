import Init
theorem heightDrift (a b : Int) :
    b*b-a*a = (b-a)*(b-a) + 2*a*(b-a) := by
  simp [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.two_mul]
  rw [Int.mul_comm b a]
  omega

