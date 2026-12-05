import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Analysis.Normed.Algebra.Ultra

/-! Use one valuation normalization on both sides of an unramified local
inclusion. The given valued uniformities and unit balls remain the originals. -/

open MonoidWithZeroHom.ValueGroup₀
open scoped NNReal

namespace Liu.FixedCompletion

set_option linter.style.haveILetI false

variable {Γ K L : Type*} [LinearOrderedCommGroupWithZero Γ]
  [Field K] [Field L] [v : Valued K Γ] [w : Valued L Γ]

/-- Restrict one common embedding of the ambient value group to the actual
value group of a nontrivial valuation. -/
@[instance_reducible] noncomputable def rankOneOfSharedEmbedding {F : Type*} [Field F]
    [u : Valued F Γ]
    [u.v.IsNontrivial] (s : Γ →*₀ ℝ≥0) (hs : StrictMono s) : u.v.RankOne where
  hom' := s.comp embedding
  strictMono' := hs.comp embedding_strictMono

/-- The valued uniformity is retained by the normed-field constructor. -/
@[instance_reducible] noncomputable def sharedNormedField (F : Type*) [Field F] [u : Valued F Γ]
    [u.v.IsNontrivial] (s : Γ →*₀ ℝ≥0) (hs : StrictMono s) : NontriviallyNormedField F :=
  letI := rankOneOfSharedEmbedding s hs (F := F)
  u.toNontriviallyNormedField

theorem sharedNorm_formula (F : Type*) [Field F] [u : Valued F Γ] [u.v.IsNontrivial]
    (s : Γ →*₀ ℝ≥0) (hs : StrictMono s) (x : F) :
    letI := sharedNormedField F s hs
    ‖x‖ = (s (u.v x) : ℝ) := by
  change ((s.comp embedding) (u.v.restrict x) : ℝ) = _
  rw [MonoidWithZeroHom.comp_apply, u.v.embedding_restrict]

/-- The norm unit ball is precisely the valuation integer ring. -/
theorem sharedNorm_unitBall (F : Type*) [Field F] [u : Valued F Γ] [u.v.IsNontrivial]
    (s : Γ →*₀ ℝ≥0) (hs : StrictMono s) (x : F) :
    letI := sharedNormedField F s hs
    ‖x‖ ≤ 1 ↔ u.v x ≤ 1 := by
  rw [sharedNorm_formula]
  norm_cast
  rw [← map_one s, hs.le_iff_le]

/-- With a common normalization the unramified inclusion is a normed
algebra. Distinct residue cardinalities therefore do not change Haar data
and do not introduce an isometry assumption into the construction. -/
@[instance_reducible] noncomputable def sharedNormedAlgebra [alg : Algebra K L]
    [v.v.IsNontrivial] [w.v.IsNontrivial]
    (s : Γ →*₀ ℝ≥0) (hs : StrictMono s)
    (hval : ∀ x : K, w.v (algebraMap K L x) = v.v x) :
    letI := sharedNormedField K s hs
    letI := sharedNormedField L s hs
    NormedAlgebra K L := by
  letI := sharedNormedField K s hs
  letI := sharedNormedField L s hs
  refine { alg with norm_smul_le := ?_ }
  intro a x
  rw [Algebra.smul_def]
  rw [norm_mul]
  exact le_of_eq (congrArg (fun r : ℝ => r * ‖x‖) (by
    rw [sharedNorm_formula,sharedNorm_formula,hval]))

theorem sharedNorm_isometry [Algebra K L] [v.v.IsNontrivial] [w.v.IsNontrivial]
    (s : Γ →*₀ ℝ≥0) (hs : StrictMono s)
    (hval : ∀ x : K, w.v (algebraMap K L x) = v.v x) :
    letI := sharedNormedField K s hs
    letI := sharedNormedField L s hs
    Isometry (algebraMap K L) := by
  letI := sharedNormedField K s hs
  letI := sharedNormedField L s hs
  apply Isometry.of_dist_eq
  intro a b
  rw [dist_eq_norm, dist_eq_norm, ← (algebraMap K L).map_sub,
    sharedNorm_formula, sharedNorm_formula, hval]

/-- The common norm is ultrametric. -/
theorem sharedNorm_isUltrametric (F : Type*) [Field F] [u : Valued F Γ] [u.v.IsNontrivial]
    (s : Γ →*₀ ℝ≥0) (hs : StrictMono s) :
    letI := sharedNormedField F s hs
    IsUltrametricDist F := by
  letI := sharedNormedField F s hs
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro a b
  simp only [sharedNorm_formula, ← NNReal.coe_max, NNReal.coe_le_coe, ← hs.monotone.map_max,
    hs.le_iff_le]
  exact u.v.map_add _ _

#print axioms sharedNorm_unitBall
#print axioms sharedNormedAlgebra
#print axioms sharedNorm_isometry

end Liu.FixedCompletion
