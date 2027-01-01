import Projective
open WeierstrassCurve WeierstrassCurve.Affine Polynomial Module
open scoped nonZeroDivisors
noncomputable section
namespace FVLT.Geometry

local instance finiteAlg : Module.Finite F[X] R := Module.Finite.of_basis (CoordinateRing.basis E)

def coords : R ≃ₗ[F] F[X] × F[X] :=
  ((CoordinateRing.basis E).equivFun.trans (LinearEquiv.finTwoArrow F[X] F[X])).restrictScalars F

theorem expand (f : R) : f = (coords f).1 • (1 : R) +
    (coords f).2 • CoordinateRing.mk E X := by
  have e := (CoordinateRing.basis E).equivFun.symm_apply_apply f
  rw [Module.Basis.equivFun_symm_apply,Fin.sum_univ_two,CoordinateRing.basis_zero,
    CoordinateRing.basis_one] at e
  exact e.symm

def box (n : ℕ) := (degreeLT F (n/2+1)).prod (degreeLT F ((n-1)/2))
def L (n : ℕ) : Submodule F R := (box n).comap coords.toLinearMap

def parametrization (n : ℕ) : L n ≃ₗ[F] ((Fin (n/2+1) → F) × (Fin ((n-1)/2) → F)) :=
  (coords.ofSubmodule' (box n)).trans ((Submodule.prodEquiv _ _).trans
    ((degreeLTEquiv F _).prodCongr (degreeLTEquiv F _)))

theorem ranks (n : ℕ) : finrank F (L n) = n/2+1+(n-1)/2 := by
  rw [(parametrization n).finrank_eq,finrank_prod,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin]

theorem dim_positive (n : ℕ) (h : 1 ≤ n) : finrank F (L n) = n := by
  rw [ranks];omega

theorem even_degree (d : WithBot ℕ) (n : ℕ) :
    2 • d ≤ ↑n ↔ d < ↑(n/2+1) := by
  cases d with
  | bot => simp [two_smul]
  | coe d =>  
    rw [two_smul,← WithBot.coe_add]
    exact (WithBot.coe_le_coe (a := d+d) (b := n)).trans ((show d+d ≤ n ↔ d < n/2+1 by omega).trans WithBot.coe_lt_coe.symm)

theorem odd_degree (d : WithBot ℕ) (n : ℕ) :
    2 • d + 3 ≤ ↑n ↔ d < ↑((n-1)/2) := by
  cases d with
  | bot => simp [two_smul]
  | coe d =>
    rw [two_smul,← WithBot.coe_add]
    exact (WithBot.coe_le_coe (a := d+d+3) (b := n)).trans
      ((show d+d+3 ≤ n ↔ d < (n-1)/2 by omega).trans WithBot.coe_lt_coe.symm)

theorem membership (f : R) (n : ℕ) : f ∈ L n ↔ wt f ≤ n := by
  change (coords f).1 ∈ degreeLT F (n/2+1) ∧ (coords f).2 ∈ degreeLT F ((n-1)/2) ↔ _
  rw [mem_degreeLT,mem_degreeLT,← even_degree,← odd_degree,← max_le_iff,← norm_degree,
    ← expand]
  unfold wt
  by_cases h : Algebra.norm F[X] f = 0
  · simp [h]
  rw [degree_eq_natDegree h]
  exact WithBot.coe_le_coe

theorem at_infinity (f : R⁰) (n : ℕ) : (f:R) ∈ L n ↔ -(n:ℤ) ≤ (chart f).2.toAdd := by
  rw [membership]
  change wt f ≤ n ↔ -(n:ℤ) ≤ -(wt f : ℤ)
  omega

theorem gap_one : ¬ ∃ f : R⁰, wt f = 1 := by
  rintro ⟨f,h⟩
  have hz : Algebra.norm F[X] (f : R) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr (nonZeroDivisors.ne_zero f.property)
  apply CoordinateRing.degree_norm_ne_one (f:R)
  rw [degree_eq_natDegree hz]
  unfold wt at h
  rw [h];rfl

theorem strict (n : ℕ) (h : 1 ≤ n) : L n < L (n+1) := by
  apply lt_of_le_of_ne
  · intro f hf
    exact (membership _ _).2 (Nat.le_succ_of_le ((membership _ _).1 hf))
  · intro eq
    have e := congrArg (fun W : Submodule F R => finrank F W) eq
    change finrank F (L n) = finrank F (L (n+1)) at e
    rw [dim_positive n h,dim_positive (n+1) (by omega)] at e
    omega
end FVLT.Geometry
