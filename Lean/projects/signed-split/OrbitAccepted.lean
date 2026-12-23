import Init
theorem orbitEnergy (a b c : Int) :
    3*(a*a + b*b + c*c) =
    (a+b+c)*(a+b+c) + (a-b)*(a-b) + (b-c)*(b-c) + (c-a)*(c-a) := by
  simp [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.two_mul]
  omega

