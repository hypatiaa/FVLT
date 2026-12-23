import Init
theorem crtMixed (a b c d : Int) :
    2*(a+b)*(c+d) - (2*a*c+2*b*d) =
    (a+b)*(c+d) - (a-b)*(c-d) := by
  simp [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.two_mul]
  omega

