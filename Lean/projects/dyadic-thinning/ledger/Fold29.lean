import Orbit29
namespace Balance29
def folded (w : ℕ → ℤ) (b : ℕ) :=
  w b + w (36-b) + w (b*17%36) + w (b*19%36)
theorem foldMass (w : ℕ → ℤ) :
    mass w = folded w 1 + folded w 5 + folded w 7 := by
  simp [mass,U,folded]
  ring
theorem foldSlack (w : ℕ → ℤ) :
    3 * (folded w 1 ^ 2 + folded w 5 ^ 2 + folded w 7 ^ 2) =
     mass w ^ 2 + (folded w 1 - folded w 5)^2 +
     (folded w 5 - folded w 7)^2 + (folded w 7 - folded w 1)^2 := by
  rw [foldMass]
  ring
theorem foldBound (X : ℕ) :
    (∑ n ∈ Finset.Ioc (X/2) X, Disp23.c n)^2 ≤
    3 * (folded (v X) 1 ^ 2 + folded (v X) 5 ^ 2 + folded (v X) 7 ^ 2) := by
  rw [← classes,foldSlack]
  exact le_trans (le_trans (le_add_of_nonneg_right (sq_nonneg _))
    (le_add_of_nonneg_right (sq_nonneg _))) (le_add_of_nonneg_right (sq_nonneg _))
#print axioms foldMass
#print axioms foldSlack
#print axioms foldBound
end Balance29
