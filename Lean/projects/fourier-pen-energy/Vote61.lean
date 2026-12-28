import Mathlib
namespace Vote61
def words : ℕ → List (List ℤ)
| 0 => [[]]
| n+1 => (words n).flatMap (fun r => [1 :: r, (-1) :: r])
def vote (r : List ℤ) : ℤ :=
  Int.sign ((r.map fun a => Int.sign (5 * a - r.sum)).sum)
theorem random_control :
    (words 5).length = 32 ∧
    ((words 5).map fun r => (3*r.sum)^2).sum = 1440 ∧
    ((words 5).map fun r => (3*r.sum - 5*vote r)^2).sum = 690 := by
  decide +kernel
end Vote61
#print axioms Vote61.random_control
