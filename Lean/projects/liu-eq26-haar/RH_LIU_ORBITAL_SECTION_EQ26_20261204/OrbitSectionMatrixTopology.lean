import ContinuousOrbitSection
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.Instances.Matrix

/-! The pointwise topology used for the orbit section agrees with the finite matrix topology
on isometries, using both the forward and inverse matrix. -/

open Topology
open scoped Matrix

namespace LiuOrbitalSection

variable {R ι : Type*} [CommRing R] [StarRing R] [Fintype ι] [DecidableEq ι]

noncomputable def liftMatrices {h : HermitianForm R (ι → R)} (g : HermitianLift h) :
    Matrix ι ι R × Matrix ι ι R :=
  (LinearMap.toMatrix (Pi.basisFun R ι) (Pi.basisFun R ι) g.1.toLinearMap,
    LinearMap.toMatrix (Pi.basisFun R ι) (Pi.basisFun R ι) g.1.symm.toLinearMap)

omit [StarRing R] in
private theorem matrix_mulVec_eq_eval (g : (ι → R) →ₗ[R] (ι → R)) (x : ι → R) :
    (LinearMap.toMatrix (Pi.basisFun R ι) (Pi.basisFun R ι) g) *ᵥ x = g x := by
  have hre (v : ι → R) : ((Pi.basisFun R ι).repr v : ι → R) = v := funext (Pi.basisFun_repr R ι v)
  simpa only [hre] using g.toMatrix_mulVec_repr (Pi.basisFun R ι) (Pi.basisFun R ι) x

variable [TopologicalSpace R] [IsTopologicalRing R]

theorem liftMatrices_isEmbedding (h : HermitianForm R (ι → R)) :
    IsEmbedding (liftMatrices (h := h)) := by
  let toEval (P : Matrix ι ι R × Matrix ι ι R) : ((ι → R) → (ι → R)) × ((ι → R) → (ι → R)) :=
    (P.1.mulVec, P.2.mulVec)
  have htoEval : Continuous toEval := (continuous_pi fun _ =>
    continuous_fst.matrix_mulVec continuous_const).prodMk (continuous_pi fun _ =>
    continuous_snd.matrix_mulVec continuous_const)
  have hcomp : toEval ∘ (liftMatrices (h := h)) = liftCoordinates := by
    funext g
    apply Prod.ext <;> funext x
    · exact matrix_mulVec_eq_eval g.1.toLinearMap x
    · exact matrix_mulVec_eq_eval g.1.symm.toLinearMap x
  have hInd : IsInducing (liftCoordinates (h := h)) := ⟨rfl⟩
  have hm : Continuous (liftMatrices (h := h)) := by
    have he : Continuous (liftCoordinates (h := h)) := continuous_induced_dom
    apply Continuous.prodMk <;> apply continuous_matrix <;> intro i j
    · simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, LinearEquiv.coe_coe]
      exact (continuous_apply i).comp ((continuous_apply (Pi.basisFun R ι j)).comp (continuous_fst.comp he))
    · simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, LinearEquiv.coe_coe]
      exact (continuous_apply i).comp ((continuous_apply (Pi.basisFun R ι j)).comp (continuous_snd.comp he))
  refine ⟨IsInducing.of_comp hm htoEval (by rw [hcomp]; exact hInd), ?_⟩
  intro g g' heq
  have hv : liftCoordinates g = liftCoordinates g' := by
    rw [← hcomp]
    exact congrArg toEval heq
  apply Subtype.ext
  exact LinearEquiv.ext (fun x => congrFun (congrArg Prod.fst hv) x)

#print axioms liftMatrices_isEmbedding

end LiuOrbitalSection
