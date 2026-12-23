import Init
theorem twistSign (p n q r : Int) :
    (p-n)*(q-r) - (p+n)*(q+r) = -2*(p*r+n*q) := by
  simp [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.two_mul]
  omega

