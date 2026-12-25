import PhaseCut
namespace ClockSign
def UnitSign (u : ℤ) := u = 1 ∨ u = -1
theorem reversal (p c d i j : ℤ) (hp : UnitSign p) (hc : UnitSign c)
    (hd : UnitSign d) (hi : UnitSign i) (hj : UnitSign j) :
    (-p)*d*j = -(p*c*i) ↔ (c = d ↔ i = j) := by
  rcases hp with rfl|rfl <;> rcases hc with rfl|rfl <;>
    rcases hd with rfl|rfl <;> rcases hi with rfl|rfl <;>
    rcases hj with rfl|rfl <;> decide
theorem zero (p c : ℤ) : p*c*0 = 0 := by ring
theorem signOnly (m n : ℤ) : m + (-n) = 0 ↔ m = n := by omega
variable {I J : Type}
def same (s : I → ℚ) (t : J → ℚ) (A : J → I → ℚ) (j : J) (i : I) :=
  (A j i + t j * A j i * s i)/2
def opp (s : I → ℚ) (t : J → ℚ) (A : J → I → ℚ) (j : J) (i : I) :=
  (A j i - t j * A j i * s i)/2
variable (s : I → ℚ) (t : J → ℚ) (A : J → I → ℚ)
theorem split (j : J) (i : I) : same s t A j i + opp s t A j i = A j i := by
  unfold same opp; ring
theorem anti (hs : ∀ i, s i ^ 2 = 1) :
    (∀ j i, t j * A j i = -(A j i * s i)) ↔ same s t A = 0 := by
  constructor
  · intro h; funext j i
    change same s t A j i = 0
    unfold same
    rw [h j i, neg_mul, mul_assoc, ← pow_two, hs]; ring
  · intro h j i
    have z : same s t A j i = 0 := by rw [h];rfl
    unfold same at z
    have a := congrArg (fun x : ℚ => x * s i) z
    linear_combination 2*a - (t j * A j i)*(hs i)
theorem support :
    (∀ j i, t j * A j i = -(A j i * s i)) ↔
    ∀ j i, A j i ≠ 0 → t j = -s i := by
  constructor
  · intro h j i nz
    apply mul_right_cancel₀ nz
    rw [h];ring
  · intro h j i
    by_cases z : A j i = 0
    · simp [z]
    rw [h j i z];ring
#print axioms reversal
#print axioms zero
#print axioms signOnly
#print axioms split
#print axioms anti
#print axioms support
end ClockSign
