import Init

structure Row where
  U : Int
  cross : Int
  lo : Int
  hi : Int

def B (r : Row) : Int := r.U + 2 * r.cross

def sumU : List Row → Int
  | [] => 0
  | r :: rs => r.U + sumU rs

def sumB : List Row → Int
  | [] => 0
  | r :: rs => B r + sumB rs

def sumLo : List Row → Int
  | [] => 0
  | r :: rs => r.lo + sumLo rs

def sumHi : List Row → Int
  | [] => 0
  | r :: rs => r.hi + sumHi rs

theorem sq_eq (a : Int) : a^2 = a * a := by
  rw [Int.pow_succ, Int.pow_one]

theorem sq_add (a c : Int) :
    (a + c)^2 = a^2 + 2 * (a * c) + c^2 := by
  rw [sq_eq, sq_eq, sq_eq, Int.add_mul, Int.mul_add, Int.mul_add]
  rw [Int.mul_comm c a, Int.two_mul]
  omega

theorem excess_identity (a c Q : Int) :
    (a + c)^2 - Q = (a^2 + c^2 - Q) + 2 * (a * c) := by
  rw [sq_add, Int.two_mul]
  omega

theorem row_lower (r : Row) (hlo : r.lo ≤ 2 * r.cross) :
    r.U + r.lo ≤ B r := by
  unfold B
  omega

theorem row_upper (r : Row) (hhi : 2 * r.cross ≤ r.hi) :
    B r ≤ r.U + r.hi := by
  unfold B
  omega

theorem row_interval (r : Row)
    (hlo : r.lo ≤ 2 * r.cross) (hhi : 2 * r.cross ≤ r.hi) :
    r.U + r.lo ≤ B r ∧ B r ≤ r.U + r.hi :=
  ⟨row_lower r hlo, row_upper r hhi⟩

theorem aggregate_lower : ∀ (rs : List Row),
    (∀ r, r ∈ rs → r.lo ≤ 2 * r.cross) →
    sumU rs + sumLo rs ≤ sumB rs
  | [], _ => by simp [sumU, sumLo, sumB]
  | r :: rs, h => by
      have hr : r.lo ≤ 2 * r.cross := h r (by simp)
      have htail : ∀ s, s ∈ rs → s.lo ≤ 2 * s.cross := by
        intro s hs
        exact h s (by simp [hs])
      have ih := aggregate_lower rs htail
      have hrow := row_lower r hr
      simp only [sumU, sumLo, sumB]
      omega

theorem aggregate_upper : ∀ (rs : List Row),
    (∀ r, r ∈ rs → 2 * r.cross ≤ r.hi) →
    sumB rs ≤ sumU rs + sumHi rs
  | [], _ => by simp [sumU, sumHi, sumB]
  | r :: rs, h => by
      have hr : 2 * r.cross ≤ r.hi := h r (by simp)
      have htail : ∀ s, s ∈ rs → 2 * s.cross ≤ s.hi := by
        intro s hs
        exact h s (by simp [hs])
      have ih := aggregate_upper rs htail
      have hrow := row_upper r hr
      simp only [sumU, sumHi, sumB]
      omega

theorem positive_certificate (rs : List Row)
    (hlo : ∀ r, r ∈ rs → r.lo ≤ 2 * r.cross)
    (hpos : 0 < sumU rs + sumLo rs) :
    0 < sumB rs := by
  have h := aggregate_lower rs hlo
  omega

theorem negative_certificate (rs : List Row)
    (hhi : ∀ r, r ∈ rs → 2 * r.cross ≤ r.hi)
    (hneg : sumU rs + sumHi rs < 0) :
    sumB rs < 0 := by
  have h := aggregate_upper rs hhi
  omega
#print axioms positive_certificate
#print axioms negative_certificate
