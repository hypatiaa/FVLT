import Init

structure Row where
  L : Int
  R : Int
  Q : Int
  w : Int

def A (r : Row) : Int := 2 * r.L^2 + 2 * r.R^2 - r.Q
def B (r : Row) : Int := (r.L + r.R)^2 - r.Q
def D (r : Row) : Int := (r.L - r.R)^2

def sumA : List Row → Int
  | [] => 0
  | r :: rs => A r + sumA rs

def sumB : List Row → Int
  | [] => 0
  | r :: rs => B r + sumB rs

def sumW : List Row → Int
  | [] => 0
  | r :: rs => r.w + sumW rs

theorem sq_eq (a : Int) : a^2 = a * a := by
  rw [Int.pow_succ, Int.pow_one]

theorem sq_add (L R : Int) :
    (L + R)^2 = L^2 + 2 * (L * R) + R^2 := by
  rw [sq_eq, sq_eq, sq_eq, Int.add_mul, Int.mul_add, Int.mul_add]
  rw [Int.mul_comm R L, Int.two_mul]
  omega

theorem sq_sub (L R : Int) :
    (L - R)^2 = L^2 - 2 * (L * R) + R^2 := by
  rw [sq_eq, sq_eq, sq_eq, Int.sub_mul, Int.mul_sub, Int.mul_sub]
  rw [Int.mul_comm R L, Int.two_mul]
  omega

theorem D_nonneg (r : Row) : 0 ≤ D r := by
  unfold D
  exact Int.sq_nonneg (r.L - r.R)

theorem A_eq_B_add_D (r : Row) : A r = B r + D r := by
  unfold A B D
  rw [sq_add, sq_sub]
  omega

theorem row_bound (r : Row) (h : r.w ≤ D r) : B r ≤ A r - r.w := by
  have hid := A_eq_B_add_D r
  omega

theorem aggregate_bound : ∀ (rs : List Row),
    (∀ r, r ∈ rs → r.w ≤ D r) →
    sumB rs ≤ sumA rs - sumW rs
  | [], _ => by simp [sumA, sumB, sumW]
  | r :: rs, h => by
      have hr : r.w ≤ D r := h r (by simp)
      have htail : ∀ s, s ∈ rs → s.w ≤ D s := by
        intro s hs
        exact h s (by simp [hs])
      have ih := aggregate_bound rs htail
      have hrow := row_bound r hr
      simp only [sumA, sumB, sumW]
      omega

theorem sumW_nonneg : ∀ (rs : List Row),
    (∀ r, r ∈ rs → 0 ≤ r.w) → 0 ≤ sumW rs
  | [], _ => by simp [sumW]
  | r :: rs, h => by
      have hr : 0 ≤ r.w := h r (by simp)
      have htail : ∀ s, s ∈ rs → 0 ≤ s.w := by
        intro s hs
        exact h s (by simp [hs])
      have ih := sumW_nonneg rs htail
      simp only [sumW]
      omega

theorem compensation_certificate (rs : List Row)
    (hD : ∀ r, r ∈ rs → r.w ≤ D r)
    (hneg : sumA rs - sumW rs < 0) :
    sumB rs < 0 := by
  have h := aggregate_bound rs hD
  omega

#print axioms sq_eq
#print axioms sq_add
#print axioms sq_sub
#print axioms D_nonneg
#print axioms A_eq_B_add_D
#print axioms row_bound
#print axioms aggregate_bound
#print axioms sumW_nonneg
#print axioms compensation_certificate
