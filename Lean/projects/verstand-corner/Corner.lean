import Std

/- Doubled pixel centers give exact integer coordinates. No rounding hypothesis.
   Apply the identity separately to x and y. -/
namespace Verstand
abbrev Point := Int × Int
def opposite (u v : Point) : Point := (-(u.1 + v.1), -(u.2 + v.2))
def Affine (f : Point → Int) : Prop :=
  ∀ p q : Point, f (p.1 + q.1, p.2 + q.2) + f (0,0) = f p + f q

theorem affineGrid (h a b : Int) :
    Affine (fun p => h + p.1 * a + p.2 * b) := by
  intro p q
  simp only [Int.add_mul, Int.zero_mul]
  omega

theorem exactSum (f : Point → Int) (hf : Affine f) (u v : Point) :
    f u + f v + f (opposite u v) = 3 * f (0,0) := by
  have h := hf (u.1 + v.1, u.2 + v.2) (opposite u v)
  simp only [opposite, Int.add_right_neg] at h
  have h' := hf u v
  unfold opposite
  omega

theorem exactMean (f : Point → Int) (hf : Affine f) (u v : Point) :
    (f u + f v + f (opposite u v)) / 3 = f (0,0) := by
  rw [exactSum f hf u v]
  omega

theorem horizontalVertical (x y : Int) (hx : x = -1 ∨ x = 1)
    (hy : y = -1 ∨ y = 1) :
    opposite (x,0) (0,y) = (-x,-y) ∧
    (3 * (-y) + (-x) + 5 = 1 ∨ 3 * (-y) + (-x) + 5 = 3 ∨
     3 * (-y) + (-x) + 5 = 7 ∨ 3 * (-y) + (-x) + 5 = 9) := by
  constructor
  · simp [opposite]
  · omega

/-- Universality matters. A single constant field cannot distinguish corners. -/
theorem universalIff (u v w : Point) :
    (∀ f : Point → Int, Affine f → f u + f v + f w = 3 * f (0,0)) ↔
    w = opposite u v := by
  constructor
  · intro h
    have x := h Prod.fst (by intro p q; simp)
    have y := h Prod.snd (by intro p q; simp)
    apply Prod.ext <;> simp only [opposite] <;> omega
  · rintro rfl f hf
    exact exactSum f hf u v

theorem curvedCounterexample :
    let f : Point → Int := fun p => 3 * p.1 * p.2
    (f (1,0) + f (0,1) + f (opposite (1,0) (0,1))) / 3 ≠ f (0,0) := by
  decide
end Verstand

#print axioms Verstand.affineGrid
#print axioms Verstand.exactSum
#print axioms Verstand.exactMean
#print axioms Verstand.horizontalVertical
#print axioms Verstand.universalIff
#print axioms Verstand.curvedCounterexample

