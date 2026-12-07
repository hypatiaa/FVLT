import StaircaseEvaluation

/-!
Definitions adapted from leanprover-community/riemann-hypothesis,
commit c5a6c91c7753bcd3e11563c6637b538ecf31b89c,
`src/Lib/GLn/SchurModule/Basic.lean`. The five definitions below retain the
upstream bodies under a distinct namespace. See UPSTREAM_PROVENANCE.md.
-/

open scoped BigOperators
open Matrix MvPolynomial

namespace HookRH.PinnedHighestPolyPort

noncomputable section

section Definitions

variable (m R : Type) [CommRing R]

abbrev MatrixPoly : Type := MvPolynomial (m × ℕ) R

abbrev Tableau (N : ℕ) (k : ℕ → ℕ) : Type := ∀ h : Fin N, Fin (k h) → Fin h → m

variable {m} {h N : ℕ} {k : ℕ → ℕ} {σ : Type}

def minor (I : Fin h → m) : MatrixPoly m R := det (of fun a b ↦ X (I a, b))

def tableauPoly (e : σ → m) (T : Tableau σ N k) : MatrixPoly m R :=
  ∏ h : Fin N, ∏ j : Fin (k h), minor (m := m) R (e ∘ T h j)

variable {Φ : Type} [Fintype Φ] (κ : Φ → ℕ → ℕ)

def highestPoly (N : Φ → ℕ) : MatrixPoly ((τ : Φ) × Fin (N τ)) R :=
  ∏ τ : Φ,
    tableauPoly R (Sigma.mk τ) (fun h _ ↦ Fin.castLE h.is_le' : Tableau (Fin (N τ)) (N τ) (κ τ))

end Definitions

variable {K Φ : Type} [CommRing K] [Fintype Φ]

/-- Substitute the complex or other target-ring entries into the integer
polynomial at their original dependent row and natural-number column indices. -/
def evaluate (N : Φ → ℕ) (A : (v : Φ) → Fin (N v) → ℕ → K) :
    MatrixPoly ((v : Φ) × Fin (N v)) ℤ →+* K :=
  eval₂Hom (Int.castRingHom K) (fun p => A p.1.1 p.1.2 p.2)

theorem highestPoly_eval_siteProduct
    (N : Φ → ℕ) (κ : Φ → ℕ → ℕ) (A : (v : Φ) → Fin (N v) → ℕ → K) :
    evaluate N A (highestPoly ℤ κ N) =
      ∏ v, ∏ h : Fin (N v), ActualStaircase.siteMinor (A v) h.val ^ κ v h.val := by
  rw [highestPoly, map_prod]
  apply Finset.prod_congr rfl
  intro v _
  rw [tableauPoly, map_prod]
  apply Finset.prod_congr rfl
  intro h _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_pow]
  congr 1
  rw [minor, RingHom.map_det, ActualStaircase.siteMinor, dite_eq_left h.is_le']
  congr 1
  ext i j
  simp [evaluate, ActualStaircase.activeBlock]

theorem highestPoly_eval_staircase
    (N : Φ → ℕ) (κ : Φ → ℕ → ℕ) (n B D : ℕ) (hq : ∀ v, n + 1 < N v)
    (hκ : ∀ v h, κ v h = ActualStaircase.multiplicity (n + 1) B D h)
    (A : (v : Φ) → Fin (N v) → ℕ → K) :
    evaluate N A (highestPoly ℤ κ N) =
      ∏ v, Archimedean.staircasePoly (ActualStaircase.activeBlock (A v) (hq v).le) B D := by
  rw [highestPoly_eval_siteProduct]
  apply Finset.prod_congr rfl
  intro v _
  simp only [hκ v]
  exact ActualStaircase.siteProduct_eq_staircasePoly (A v) (hq v) B D

theorem highestPoly_eval_staircase_square
    (N : Φ → ℕ) (κ : Φ → ℕ → ℕ) (n B D : ℕ) (hq : ∀ v, n + 1 < N v)
    (hκ : ∀ v h, κ v h = ActualStaircase.multiplicity (n + 1) B D h)
    (A : (v : Φ) → Matrix (Fin (N v)) (Fin (N v)) K) :
    evaluate N (fun v => ActualStaircase.squareAssignment (A v)) (highestPoly ℤ κ N) =
      ∏ v, Archimedean.staircasePoly (Archimedean.leadingBlock (A v) (hq v).le) B D := by
  rw [highestPoly_eval_staircase N κ n B D hq hκ]
  simp only [ActualStaircase.activeBlock_squareAssignment]

theorem highestPoly_eval_at_zero
    (N : Φ → ℕ) (κ : Φ → ℕ → ℕ) (B D : ℕ)
    (hκ : ∀ v h, κ v h = ActualStaircase.multiplicity 0 B D h)
    (A : (v : Φ) → Fin (N v) → ℕ → K) :
    evaluate N A (highestPoly ℤ κ N) = 1 := by
  rw [highestPoly_eval_siteProduct]
  apply Finset.prod_eq_one
  intro v _
  simp only [hκ v]
  exact ActualStaircase.siteProduct_at_zero (A v) B D

end

end HookRH.PinnedHighestPolyPort
