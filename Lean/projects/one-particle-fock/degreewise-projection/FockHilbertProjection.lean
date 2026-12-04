import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic

/-! Orthogonal projection on a Hilbert direct sum of particle-number blocks. -/

noncomputable section
open scoped ENNReal

namespace FVLT.FockHilbert

variable {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)]
  [∀ n, InnerProductSpace ℂ (H n)]

/-- The Hilbert sum of the designated subspaces, inside the sum of all blocks. -/
def sector (K : ∀ n, Submodule ℂ (H n)) : Submodule ℂ (lp H 2) where
  carrier := {x | ∀ n, x n ∈ K n}
  zero_mem' n := (K n).zero_mem
  add_mem' hx hy n := (K n).add_mem (hx n) (hy n)
  smul_mem' a _ hx n := (K n).smul_mem a (hx n)

variable (K : ∀ n, Submodule ℂ (H n)) [∀ n, CompleteSpace (K n)]

theorem isClosed_sector : IsClosed ((sector K : Submodule ℂ (lp H 2)) : Set (lp H 2)) := by
  change IsClosed {x : lp H 2 | ∀ n, x n ∈ K n}
  rw [show {x : lp H 2 | ∀ n, x n ∈ K n} = ⋂ n,
    (lp.evalCLM ℂ H 2 n) ⁻¹' ((K n) : Set (H n)) by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
      rfl]
  refine isClosed_iInter fun n => IsClosed.preimage (lp.evalCLM ℂ H 2 n).continuous ?_
  exact (completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace (K n))).isClosed

variable [∀ n, CompleteSpace (H n)]

instance sectorCompleteSpace : CompleteSpace (sector K) :=
  (isClosed_sector K).completeSpace_coe

/-- Orthogonal projection defined on every square-summable state. -/
def projection : lp H 2 →L[ℂ] lp H 2 := (sector K).starProjection

theorem projection_apply (x : lp H 2) (n : ℕ) :
    projection K x n = (K n).starProjection (x n) := by
  have pointwise (j : ℕ) : ‖(K j).starProjection (x j)‖ ≤ ‖x j‖ :=
    (K j).norm_starProjection_apply_le (x j)
  let y : lp H 2 := ⟨fun j => (K j).starProjection (x j), by
    apply memℓp_gen
    refine Summable.of_nonneg_of_le (fun j => Real.rpow_nonneg (norm_nonneg _) _) ?_
      ((lp.memℓp x).summable (by norm_num))
    intro j
    exact Real.rpow_le_rpow (norm_nonneg _) (pointwise j) (by positivity)⟩
  have hy : y ∈ sector K := fun j => (K j).starProjection_apply_mem (x j)
  have hp : projection K x = y := by
    apply (sector K).eq_starProjection_of_mem_of_inner_eq_zero hy
    intro w hw
    have hz (j : ℕ) : inner ℂ ((x - y) j) (w j) = 0 :=
      (K j).starProjection_inner_eq_zero _ _ (hw j)
    simp only [lp.inner_eq_tsum, hz, tsum_zero]
  exact congrArg (fun z : lp H 2 => z n) hp

theorem projection_norm_le : ‖projection K‖ ≤ 1 :=
  (sector K).starProjection_norm_le

theorem projection_fixed_iff (x : lp H 2) :
    projection K x = x ↔ ∀ n, x n ∈ K n :=
  (sector K).starProjection_eq_self_iff

theorem projection_range : (projection K).toLinearMap.range = sector K := by
  ext x
  change (∃ y, projection K y = x) ↔ x ∈ sector K
  constructor
  · rintro ⟨y, rfl⟩
    exact (sector K).starProjection_apply_mem y
  · intro hx
    exact ⟨x, (projection_fixed_iff K x).mpr hx⟩

theorem projection_inner_selfAdjoint (x y : lp H 2) :
    inner ℂ (projection K x) y = inner ℂ x (projection K y) :=
  (sector K).inner_starProjection_left_eq_right x y

end FVLT.FockHilbert

#print axioms FVLT.FockHilbert.projection_apply
#print axioms FVLT.FockHilbert.projection_norm_le
#print axioms FVLT.FockHilbert.projection_range
#print axioms FVLT.FockHilbert.projection_inner_selfAdjoint
