import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The point-test overlap on the actual finite matrix shape of Liu §34.2.1. -/

namespace LiuMarkedPointMass

open Matrix

noncomputable section

variable {R m n : Type*} [CommRing R] [Fintype R] [DecidableEq R]
  [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The integral matrix box has mass one. The point test is an indicator in
the residue quotient of that box. -/
def pointOverlap (P : Matrix m n R) (g : Matrix n n R) : ℝ := by
  classical
  exact (∑ X : Matrix m n R, if X = P ∧ X * g = P then (1 : ℝ) else 0) /
    (Fintype.card (Matrix m n R) : ℝ)

theorem pointOverlap_eq (P : Matrix m n R) (L : Matrix n m R) (hL : L * P = 1)
    (g : Matrix n n R) :
    pointOverlap P g = if g = 1 then (Fintype.card (Matrix m n R) : ℝ)⁻¹ else 0 := by
  classical
  have hfix : P * g = P ↔ g = 1 := by
    constructor
    · intro h
      calc
        g = (L * P) * g := by rw [hL, one_mul]
        _ = L * (P * g) := Matrix.mul_assoc _ _ _
        _ = 1 := by rw [h, hL]
    · rintro rfl
      exact Matrix.mul_one _
  unfold pointOverlap
  by_cases hg : g = 1
  · subst g
    simp [Finset.sum_ite_eq']
  · rw [ite_eq_right hg]
    have hzero (X : Matrix m n R) : ¬(X = P ∧ X * g = P) := by
      rintro ⟨rfl, h⟩
      exact hg (hfix.mp h)
    simp [hzero]

/-- Averaging the point overlap over the invertible residue matrices gives
the exact marked mass 1/(w₀ Bξ). The finite ring can be a product of residue
rings, so this applies to the joint marked quotient when its Haar pushforward
is uniform. -/
theorem markedPointMass (P : Matrix m n R) (L : Matrix n m R) (hL : L * P = 1) :
    (∑ g : (Matrix n n R)ˣ, pointOverlap P (g : Matrix n n R)) /
      (Fintype.card (Matrix n n R)ˣ : ℝ) =
    ((Fintype.card (Matrix n n R)ˣ : ℝ) * (Fintype.card (Matrix m n R) : ℝ))⁻¹ := by
  classical
  simp_rw [pointOverlap_eq P L hL]
  have hunits (g : (Matrix n n R)ˣ) : (g : Matrix n n R) = 1 ↔ g = 1 :=
    ⟨fun h => Units.ext h, fun h => by simp [h]⟩
  simp only [hunits, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [div_eq_mul_inv, _root_.mul_inv_rev]

variable {t : Type*} [Fintype t] [DecidableEq t]

/-- The point test used at the split marked place has upper block I and lower
block zero. Its left inverse is the projection to the upper block. -/
def markedPoint : Matrix (n ⊕ t) n R :=
  fun i j => i.elim (fun k => (1 : Matrix n n R) k j) (fun _ => 0)

def upperProjection : Matrix n (n ⊕ t) R :=
  fun i j => j.elim (fun k => (1 : Matrix n n R) i k) (fun _ => 0)

omit [Fintype R] [DecidableEq R] [DecidableEq t] in
theorem upperProjection_mul_markedPoint :
    (upperProjection : Matrix n (n ⊕ t) R) * (markedPoint : Matrix (n ⊕ t) n R) =
      (1 : Matrix n n R) := by
  ext i j
  simp [upperProjection, markedPoint, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem liu_marked_mass :
    (∑ g : (Matrix n n R)ˣ, pointOverlap (markedPoint (t := t)) (g : Matrix n n R)) /
      (Fintype.card (Matrix n n R)ˣ : ℝ) =
    ((Fintype.card (Matrix n n R)ˣ : ℝ) * (Fintype.card (Matrix (n ⊕ t) n R) : ℝ))⁻¹ :=
  markedPointMass markedPoint upperProjection upperProjection_mul_markedPoint

end

end LiuMarkedPointMass

#print axioms LiuMarkedPointMass.pointOverlap_eq
#print axioms LiuMarkedPointMass.markedPointMass
#print axioms LiuMarkedPointMass.liu_marked_mass
