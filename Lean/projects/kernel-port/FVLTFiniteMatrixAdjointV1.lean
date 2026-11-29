import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic

/-! Explicit finite complex sum-inner-product realization and matrix action. -/
namespace FVLT.FiniteMatrixAdjointV1
noncomputable section
variable {D : Type*} [Fintype D] [DecidableEq D]

abbrev State (D : Type*) := D → ℂ
def inner (x y : State D) : ℂ := ∑ d, star (x d)*y d
def normSq (x : State D) : ℝ := ∑ d, Complex.normSq (x d)
def basis (d : D) : State D := Pi.single d 1

def action (A : Matrix D D ℂ) : State D →ₗ[ℂ] State D where
  toFun x d := ∑ e, A d e*x e
  map_add' x y := by funext d; simp [mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    funext d
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    change A d e*(c*x e)=c*(A d e*x e)
    ring

theorem action_basis (A : Matrix D D ℂ) (b d : D) : action A (basis b) d=A d b := by
  simp [action,basis,Pi.single_apply]

theorem basis_inner (b d : D) : inner (basis b) (basis d) = if b=d then 1 else 0 := by
  simp [inner,basis,Pi.single_apply,eq_comm]

omit [DecidableEq D] in
theorem inner_self (x : State D) : inner x x = (normSq x : ℂ) := by
  simp only [inner,normSq,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]
  rfl

omit [DecidableEq D] in
theorem normSq_nonneg (x : State D) : 0≤normSq x :=
  Finset.sum_nonneg (fun d _ => Complex.normSq_nonneg (x d))

omit [DecidableEq D] in
theorem normSq_pos (x : State D) (hx : x≠0) : 0<normSq x := by
  classical
  have he : ∃ d, x d≠0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨d,hd⟩ := he
  exact Finset.sum_pos' (fun e _ => Complex.normSq_nonneg (x e))
    ⟨d,Finset.mem_univ d,Complex.normSq_pos.mpr hd⟩

omit [DecidableEq D] in
theorem action_adjoint (A : Matrix D D ℂ) (x y : State D) :
    inner (action A x) y = inner x (action A.conjTranspose y) := by
  simp only [inner,action,LinearMap.coe_mk,AddHom.coe_mk,star_sum,star_mul,
    Finset.sum_mul,Finset.mul_sum,Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro d _
  ring

end
end FVLT.FiniteMatrixAdjointV1
