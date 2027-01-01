import Mathlib

namespace FVLT.Marked

def Rel (a b c : ℤ) : Prop := a + b + c = 0 ∧ (b - c) % 3 = 0

def Coords (a b c m n : ℤ) : Prop :=
  a = -2*m+n ∧ b = m-2*n ∧ c = m+n

theorem basis (a b c : ℤ) :
    Rel a b c ↔ ∃ m n : ℤ, Coords a b c m n := by
  unfold Rel Coords
  constructor
  · intro h
    refine ⟨c - (c-b)/3, (c-b)/3, ?_⟩
    omega
  · rintro ⟨m,n,h⟩
    omega

theorem unique {a b c m n p q : ℤ} (h : Coords a b c m n)
    (k : Coords a b c p q) : m = p ∧ n = q := by
  unfold Coords at *
  omega

theorem principalBasis (principal : ℤ → ℤ → ℤ → Prop)
    (pic : ∀ a b c, principal a b c ↔ Rel a b c) (a b c : ℤ) :
    principal a b c ↔ ∃ m n : ℤ, Coords a b c m n :=
  (pic a b c).trans (basis a b c)

def Step (a b c : ℤ) : Prop :=
  (a = -2 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = -2 ∧ c = 1)

theorem box720 {a b c : ℤ} (_ha : -4 ≤ a ∧ a ≤ 4)
    (hb : -2 ≤ b ∧ b ≤ 2) (hc : -1 ≤ c ∧ c ≤ 1) :
    Rel a b c ↔ (a = 0 ∧ b = 0 ∧ c = 0) ∨ Step a b c ∨ Step (-a) (-b) (-c) := by
  unfold Rel Step
  obtain ⟨hl,hu⟩ := hc
  interval_cases c <;> omega

theorem thirdMove : Rel 1 1 (-2) ∧ ¬ Step 1 1 (-2) ∧ ¬ Step (-1) (-1) 2 := by
  unfold Rel Step
  omega

theorem clock (a b c : ℤ) :
    (3*(a+b+c)+2*(b-c)) % 6 = 0 ↔
      (a+b+c) % 2 = 0 ∧ (b-c) % 3 = 0 := by
  omega

theorem clockAtDegreeZero {a b c : ℤ} (h : a+b+c = 0) :
    (3*(a+b+c)+2*(b-c)) % 6 = 0 ↔ Rel a b c := by
  rw [clock]
  unfold Rel
  omega

-- Inverse marked classes of order t. Coordinates in the basis
-- (-2,1,1), (-t,t,0). No positivity needed for the integer identity.
theorem inverseMarks (t a b c : ℤ) :
    (a+b+c = 0 ∧ t ∣ b-c) ↔
    ∃ m n : ℤ, a = -2*m-t*n ∧ b = m+t*n ∧ c = m := by
  constructor
  · rintro ⟨h, n, hn⟩
    refine ⟨c,n,?_,?_,rfl⟩ <;> omega
  · rintro ⟨m,n,h₁,h₂,h₃⟩
    exact ⟨by omega, n, by omega⟩

section
variable {A G : Type*} [AddCommGroup A] [AddCommGroup G]

-- A represents degree-zero divisors on the marks. G represents Pic⁰.
theorem sameFiber (φ : A →+ G) (x y : A) :
    φ x = φ y ↔ x - y ∈ φ.ker := by
  change φ x = φ y ↔ φ (x - y) = 0
  rw [map_sub, sub_eq_zero]

theorem quotientImage (φ : A →+ G) :
    Nonempty ((A ⧸ φ.ker) ≃+ φ.range) :=
  ⟨QuotientAddGroup.quotientKerEquivRange φ⟩

theorem descends {B : Type*} (φ : A →+ G) (f : A → B) :
    (∀ x y, φ x = φ y → f x = f y) ↔
    (∀ x k, k ∈ φ.ker → f (x + k) = f x) := by
  constructor
  · intro h x k hk
    change φ k = 0 at hk
    apply h
    rw [map_add, hk, add_zero]
  · intro h x y hxy
    have e := h y (x-y) ((sameFiber φ x y).mp hxy)
    rw [add_comm y, sub_add_cancel] at e
    exact e
end
end FVLT.Marked

namespace FVLT.Marked
theorem recover720 {a b c : ℤ} (hb : -2 ≤ b ∧ b ≤ 2)
    (h : Rel a b c) (seat : c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  unfold Rel at h
  omega

theorem recoverHidden {a b c : ℤ} (h : Rel a b c)
    (seat : c = 0) : ∃ k : ℤ, a = -3*k ∧ b = 3*k := by
  unfold Rel at h
  exact ⟨b/3, by omega, by omega⟩
end FVLT.Marked
