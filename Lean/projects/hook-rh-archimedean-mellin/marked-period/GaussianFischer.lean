import GaussianMonomials
import GaussianRadius
import Mathlib.Algebra.MvPolynomial.Eval

/-! The phase-preserving Fock pairing on all ambient Gaussian coordinates. -/

open MeasureTheory

noncomputable section

namespace RelativeFock

variable {ι : Type*} [Fintype ι]

def gaussianEntryLaw (ι : Type*) [Fintype ι] : Measure (ι → ℂ) :=
  Measure.pi (fun _ : ι ↦ complexGaussian)

def gaussianMonomial (a : ι →₀ ℕ) (z : ι → ℂ) : ℂ := ∏ i, z i ^ a i

private theorem star_mul_monomial_eq (a b : ι →₀ ℕ) (z : ι → ℂ) :
    star (gaussianMonomial a z) * gaussianMonomial b z = ∏ i, mixed (a i) (b i) (z i) := by
  simp [gaussianMonomial, mixed, Finset.prod_mul_distrib]

open scoped Classical in
theorem gaussian_ambient_monomial (a b : ι →₀ ℕ) :
    Integrable (fun z ↦ star (gaussianMonomial a z) * gaussianMonomial b z)
      (gaussianEntryLaw ι) ∧
    (∫ z, star (gaussianMonomial a z) * gaussianMonomial b z ∂gaussianEntryLaw ι) =
      if a = b then ∏ i, ((a i).factorial : ℂ) else 0 := by
  classical
  let := complexGaussian_probability
  simp_rw [star_mul_monomial_eq]
  refine ⟨Integrable.fintype_prod (fun i ↦ (gaussian_mixed_monomial (a i) (b i)).1), ?_⟩
  rw [gaussianEntryLaw, integral_fintype_prod_eq_prod]
  simp_rw [(gaussian_mixed_monomial _ _).2]
  by_cases h : a = b
  · subst b
    simp
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra! hn
      exact h (Finsupp.ext hn)
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

open MvPolynomial in
/-- The Hermitian Fischer pairing in coefficient coordinates. The star on the first
coefficient is essential when the two vectors differ. -/
def fischer (P Q : MvPolynomial ι ℂ) : ℂ := by
  classical
  exact ∑ a ∈ P.support, ∑ b ∈ Q.support, (star (P.coeff a) * Q.coeff b) *
    (if a = b then ∏ i, ((a i).factorial : ℂ) else 0)

private theorem polynomial_expansion (P Q : MvPolynomial ι ℂ) (z : ι → ℂ) :
    star (MvPolynomial.eval z P) * MvPolynomial.eval z Q =
      ∑ a ∈ P.support, ∑ b ∈ Q.support, (star (P.coeff a) * Q.coeff b) *
        (star (gaussianMonomial a z) * gaussianMonomial b z) := by
  classical
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', star_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [gaussianMonomial, star_mul']
  ring

private theorem polynomial_term_integrable (P Q : MvPolynomial ι ℂ) (a b : ι →₀ ℕ) :
    Integrable (fun z ↦ (star (P.coeff a) * Q.coeff b) *
      (star (gaussianMonomial a z) * gaussianMonomial b z)) (gaussianEntryLaw ι) :=
  (gaussian_ambient_monomial a b).1.const_mul _

/-- Integrating the mixed complex polynomial readout gives the full Fischer pairing. -/
theorem gaussian_fischer (P Q : MvPolynomial ι ℂ) :
    Integrable (fun z ↦ star (MvPolynomial.eval z P) * MvPolynomial.eval z Q)
      (gaussianEntryLaw ι) ∧
    (∫ z, star (MvPolynomial.eval z P) * MvPolynomial.eval z Q ∂gaussianEntryLaw ι) =
      fischer P Q := by
  classical
  simp_rw [polynomial_expansion P Q]
  have hinner (a : ι →₀ ℕ) : Integrable (fun z ↦ ∑ b ∈ Q.support,
      (star (P.coeff a) * Q.coeff b) * (star (gaussianMonomial a z) * gaussianMonomial b z))
        (gaussianEntryLaw ι) :=
    integrable_finsetSum _ (fun b _ ↦ polynomial_term_integrable P Q a b)
  refine ⟨integrable_finsetSum _ (fun a _ ↦ hinner a), ?_⟩
  rw [integral_finsetSum _ (fun a _ ↦ hinner a)]
  unfold fischer
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ ↦ polynomial_term_integrable P Q a b)]
  apply Finset.sum_congr rfl
  intro b _
  rw [integral_const_mul, (gaussian_ambient_monomial a b).2]

end RelativeFock
