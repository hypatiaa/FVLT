import Init
theorem windingLeak (u v : Int) :
    (u+v)*(u+v)+(u-v)*(u-v) = 2*(u*u+v*v) := by
  simp [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.two_mul]
  rw [Int.mul_comm v u]
  omega
