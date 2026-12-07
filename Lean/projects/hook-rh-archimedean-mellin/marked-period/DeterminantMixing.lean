import MarkedGaussian
import Mathlib.Tactic.FinCases

/-! A two-row example: a determinant mark can create an off-diagonal entry. -/

open MeasureTheory

noncomputable section

namespace RelativeFock

private def diagonalDegree : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, 0, 0, 1]
private def offDiagonalDegree : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![0, 1, 1, 0]

def diagonalTerm := gaussianMonomial diagonalDegree
def offDiagonalTerm := gaussianMonomial offDiagonalDegree

private theorem gaussianMonomial_add (a b : Fin 4 →₀ ℕ) (z : Fin 4 → ℂ) :
    gaussianMonomial (a + b) z = gaussianMonomial a z * gaussianMonomial b z := by
  simp [gaussianMonomial, pow_add, Finset.prod_mul_distrib]

private def cross (a b : Fin 4 →₀ ℕ) (z : Fin 4 → ℂ) :=
  star (gaussianMonomial a z) * gaussianMonomial b z

/-- Two monomials orthogonal under the unmarked Ginibre law have mixed
coefficient −1 under the squared-determinant mark. -/
theorem gaussian_determinant_creates_cross_term :
    markedGaussianPair (gaussianEntryLaw (Fin 4)) (fun _ ↦ 1)
      diagonalTerm offDiagonalTerm = 0 ∧
    markedGaussianPair (gaussianEntryLaw (Fin 4))
      (fun z ↦ ‖diagonalTerm z - offDiagonalTerm z‖ ^ 2)
        diagonalTerm offDiagonalTerm = -1 := by
  let a := diagonalDegree
  let b := offDiagonalDegree
  have ha : a 0 = 1 := by simp [a, diagonalDegree]
  have hb : b 0 = 0 := by simp [b, offDiagonalDegree]
  have hab : a ≠ b := fun h ↦ by
    have he := congrArg (fun d : Fin 4 →₀ ℕ ↦ d 0) h
    simp [ha, hb] at he
  have hleft : a + a ≠ a + b := fun h ↦ hab (add_left_cancel h)
  have hright : a + b ≠ b + b := fun h ↦ hab (add_right_cancel h)
  have hends : a + a ≠ b + b := fun h ↦ by
    have he := congrArg (fun d : Fin 4 →₀ ℕ ↦ d 0) h
    simp [ha, hb] at he
  constructor
  · simpa [markedGaussianPair, diagonalTerm, offDiagonalTerm, a, b, ite_eq_right hab] using
      (gaussian_ambient_monomial a b).2
  · have hpoint (z : Fin 4 → ℂ) :
        ((‖diagonalTerm z - offDiagonalTerm z‖ ^ 2 : ℝ) : ℂ) *
          (star (diagonalTerm z) * offDiagonalTerm z) =
        cross (a+a) (a+b) z - cross (a+a) (b+b) z -
          cross (a+b) (a+b) z + cross (a+b) (b+b) z := by
      unfold cross diagonalTerm offDiagonalTerm
      simp only [gaussianMonomial_add]
      push_cast
      rw [← Complex.conj_mul']
      change (star (gaussianMonomial a z - gaussianMonomial b z) *
          (gaussianMonomial a z - gaussianMonomial b z)) * _ = _
      simp only [star_mul', star_sub]
      ring
    have hint (c d : Fin 4 →₀ ℕ) : Integrable (cross c d) (gaussianEntryLaw (Fin 4)) :=
      (gaussian_ambient_monomial c d).1
    unfold markedGaussianPair
    simp_rw [hpoint]
    have he := integral_add
      (((hint (a+a) (a+b)).sub (hint (a+a) (b+b))).sub (hint (a+b) (a+b))) (hint (a+b) (b+b))
    have hd := integral_sub ((hint (a+a) (a+b)).sub (hint (a+a) (b+b))) (hint (a+b) (a+b))
    have hd' := integral_sub (hint (a+a) (a+b)) (hint (a+a) (b+b))
    simp only [Pi.sub_apply] at he hd hd'
    rw [he, hd, hd']
    have hone (i : Fin 4) : (a + b) i = 1 := by
      fin_cases i <;> simp [a, b, diagonalDegree, offDiagonalDegree]
    unfold cross
    rw [(gaussian_ambient_monomial (a+a) (a+b)).2, (gaussian_ambient_monomial (a+a) (b+b)).2,
      (gaussian_ambient_monomial (a+b) (a+b)).2, (gaussian_ambient_monomial (a+b) (b+b)).2]
    simp [hleft, hright, hends, hone]

end RelativeFock
