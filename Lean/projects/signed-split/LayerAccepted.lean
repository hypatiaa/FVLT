import Init
theorem layerSaving (s c : Int) :
    (s+c)*(s+c) - s*s = c*(2*s+c) := by
  simp [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.two_mul]
  rw [Int.mul_comm c s]
  omega

