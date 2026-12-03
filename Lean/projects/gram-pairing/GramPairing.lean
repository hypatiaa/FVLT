import Mathlib

open scoped Matrix

namespace FVLT.GramPairing

variable {n m p q : Type*} [Fintype n] [Fintype q]

/-- Rows of the pairing with the independent probe columns in P. -/
def probe (H : Matrix n n ℂ) (P : Matrix n p ℂ) := Pᴴ * H

/-- Change of pairings when only the marked columns change from F to Y. -/
def residual (H : Matrix n n ℂ) (P : Matrix n p ℂ) (F Y : Matrix n m ℂ) :=
  probe H P * Y - probe H P * F

theorem residual_eq (H : Matrix n n ℂ) (P : Matrix n p ℂ) (F Y : Matrix n m ℂ) :
    residual H P F Y = probe H P * (Y - F) := (Matrix.mul_sub ..).symm

theorem transport_residual (H g : Matrix n n ℂ) (P : Matrix n p ℂ) (F : Matrix n m ℂ) :
    residual H P F (g * F) = (Pᴴ * H) * (g * F - F) := residual_eq ..

theorem pointwise_iff (g : Matrix n n ℂ) (F : Matrix n m ℂ) :
    (∀ i j, (g * F) i j = F i j) ↔ g * F - F = 0 := by
  rw [sub_eq_zero]
  exact ⟨fun h => Matrix.ext h, fun h i j => congrFun (congrFun h i) j⟩

/-- Exact invisible directions in any column matrix. -/
theorem product_zero_iff_columns (A : Matrix p n ℂ) (D : Matrix n m ℂ) :
    A * D = 0 ↔ ∀ j, A.mulVec (fun i => D i j) = 0 := by
  constructor
  · intro h j
    funext i
    exact congrFun (congrFun h i) j
  · intro h
    ext i j
    exact congrFun (h j) i

theorem residual_zero_iff (H : Matrix n n ℂ) (P : Matrix n p ℂ) (F Y : Matrix n m ℂ) :
    residual H P F Y = 0 ↔ ∀ j, (probe H P).mulVec (fun i => (Y - F) i j) = 0 := by
  rw [residual_eq, product_zero_iff_columns]

/-- Only injectivity on the allowed subspace of discrepancies is required. -/
theorem recover_on_subspace (H : Matrix n n ℂ) (P : Matrix n p ℂ) (F Y : Matrix n m ℂ)
    (V : Submodule ℂ (n → ℂ))
    (hmem : ∀ j, (fun i => (Y - F) i j) ∈ V)
    (hsep : Set.InjOn (probe H P).mulVec (V : Set (n → ℂ)))
    (h : residual H P F Y = 0) : Y = F := by
  have hcol := (residual_zero_iff H P F Y).mp h
  apply sub_eq_zero.mp
  ext i j
  have hz : (fun i => (Y - F) i j) = 0 :=
    hsep (hmem j) V.zero_mem (by simpa using hcol j)
  exact congrFun hz i

/-- If S generates the possible displacements, invisible coefficient columns
are exactly the kernel of the smaller probe matrix (Pᴴ H) S. -/
theorem coefficient_kernel_iff (H : Matrix n n ℂ) (P : Matrix n p ℂ)
    (F Y : Matrix n m ℂ) (S : Matrix n q ℂ) (C : Matrix q m ℂ)
    (hD : Y - F = S * C) :
    residual H P F Y = 0 ↔ ∀ j, (probe H P * S).mulVec (fun i => C i j) = 0 := by
  rw [residual_eq, hD, ← Matrix.mul_assoc, product_zero_iff_columns]

/-- A left inverse to the reduced pairing matrix recovers every coefficient. -/
theorem recover_coefficients [Fintype p] [DecidableEq q]
    (H : Matrix n n ℂ) (P : Matrix n p ℂ) (F Y : Matrix n m ℂ)
    (S : Matrix n q ℂ) (C : Matrix q m ℂ) (L : Matrix q p ℂ)
    (hD : Y - F = S * C) (hL : L * (probe H P * S) = 1)
    (h : residual H P F Y = 0) : C = 0 ∧ Y = F := by
  rw [residual_eq, hD, ← Matrix.mul_assoc] at h
  have hh := congrArg (fun Z => L * Z) h
  change L * ((probe H P * S) * C) = L * 0 at hh
  rw [← Matrix.mul_assoc, hL, Matrix.one_mul, Matrix.mul_zero] at hh
  exact ⟨hh, sub_eq_zero.mp (by rw [hD, hh, Matrix.mul_zero])⟩

namespace Hyperbolic

def form : Matrix (Fin 2) (Fin 2) ℂ := !![0,1; 1,0]
noncomputable def action : Matrix (Fin 2) (Fin 2) ℂ := !![2,0; 0,1/2]
def mark : Matrix (Fin 2) (Fin 1) ℂ := !![1; 0]

theorem hermitian : formᴴ = form := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [form, Matrix.conjTranspose_apply]

theorem nonsingular : form * form = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [form, Matrix.mul_apply, Fin.sum_univ_two]

theorem isometry : actionᴴ * form * action = form := by
  have htwo : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [action, form, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, htwo]

theorem invisible : residual form mark mark (action * mark) = 0 := by
  ext i j
  fin_cases i; fin_cases j
  norm_num [residual, probe, action, form, mark, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two]

theorem displaced : action * mark - mark ≠ 0 := by
  intro h
  have hh := congrFun (congrFun h 0) 0
  norm_num [action, mark, Matrix.mul_apply, Fin.sum_univ_two] at hh

end Hyperbolic
end FVLT.GramPairing
