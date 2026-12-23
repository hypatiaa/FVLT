import Init
theorem rowSplit (l r ql qr : Int) :
    (l+r)*(l+r)-(ql+qr) = (l*l-ql)+(r*r-qr)+2*l*r := by
  simp [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.two_mul]
  rw [Int.mul_comm r l]
  omega
