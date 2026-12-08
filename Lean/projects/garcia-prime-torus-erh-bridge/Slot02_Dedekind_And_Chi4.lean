import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import DedekindConjecture

/-!
# Slot 02: Dedekind Conjecture Boundary Cases & Entire `χ₄` Analytic Factor

1. Proves unconditional boundary specializations of `DedekindConjecture.Quotient` (at `k = K`)
   and `DedekindConjecture.Compositum` (when `K ≤ M` or `M ≤ K`).
2. Reproduces `chi4 : DirichletCharacter ℂ 4` verbatim from FVLT's
   `clog-block-matching/FourRestriction.lean` & `copied_libs/FourCharacter.lean`
   (defined inline here so `Slot02` does not require the 13+ transitive `clog-block-matching` /
   `CrystalBridge` files) and proves `Differentiable ℂ (DirichletCharacter.LFunction chi4)`
   plus `1 ≤ s.re → DirichletCharacter.LFunction chi4 s ≠ 0`.

Explicit boundary: for `(k = ℚ, K = ℚ(i))`, `DirichletCharacter.LFunction chi4` is the entire
factor `g`, while proving `dedekindZeta ℚ(i) s = dedekindZeta ℚ s * LFunction chi4 s` in Lean
remains an open bridge item (requires quadratic splitting / Euler product factorization over `ℤ[i]`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AlpogeSlotExperiment
namespace Slot02

open NumberField

private lemma dedekindZeta_eq_of_eq
    {A B : IntermediateField ℚ (AlgebraicClosure ℚ)}
    [hA : NumberField A] [hB : NumberField B] (h : A = B) (s : ℂ) :
    NumberField.dedekindZeta ↥A s = NumberField.dedekindZeta ↥B s := by
  subst h
  congr

/-- Unconditional boundary case of `DedekindConjecture.Quotient` when `k = K`. -/
theorem quotient_self (K : Type) [Field K] [NumberField K] :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s * NumberField.dedekindZeta K s = NumberField.dedekindZeta K s :=
  ⟨fun _ => 1, differentiable_const 1, fun _ _ => one_mul _⟩

/-- Unconditional boundary case of `DedekindConjecture.Compositum` when `K ≤ M` or `M ≤ K`. -/
theorem compositum_of_le_or_ge
    (K M : IntermediateField ℚ (AlgebraicClosure ℚ))
    [NumberField K] [NumberField M] [NumberField ↥(K ⊔ M)] [NumberField ↥(K ⊓ M)]
    (hKM : K ≤ M ∨ M ≤ K) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re →
        g s * (NumberField.dedekindZeta K s * NumberField.dedekindZeta M s) =
          NumberField.dedekindZeta ↥(K ⊔ M) s * NumberField.dedekindZeta ↥(K ⊓ M) s := by
  refine ⟨fun _ => 1, differentiable_const 1, fun s _ => ?_⟩
  rw [one_mul]
  rcases hKM with hle | hge
  · have hsup : K ⊔ M = M := sup_eq_right.mpr hle
    have hinf : K ⊓ M = K := inf_eq_left.mpr hle
    rw [dedekindZeta_eq_of_eq hsup s, dedekindZeta_eq_of_eq hinf s, mul_comm]
  · have hsup : K ⊔ M = K := sup_eq_left.mpr hge
    have hinf : K ⊓ M = M := inf_eq_right.mpr hge
    rw [dedekindZeta_eq_of_eq hsup s, dedekindZeta_eq_of_eq hinf s]

/-- Verbatim primitive mod-4 character weight from FVLT `FourRestriction.lean`. -/
def weight4 (a : ZMod 4) : ℤ :=
  if a.val = 1 then 1 else if a.val = 3 then -1 else 0

/-- Verbatim primitive mod-4 Dirichlet character `χ₄` from FVLT `FourRestriction.lean`. -/
noncomputable def chi4 : DirichletCharacter ℂ 4 where
  toFun a := (weight4 a : ℂ)
  map_one' := by exact_mod_cast (show weight4 1 = 1 by decide)
  map_mul' a b := by
    exact_mod_cast (show ∀ u v : ZMod 4, weight4 (u * v) = weight4 u * weight4 v by decide) a b
  map_nonunit' a h := by
    have hc : ¬a.val.Coprime 4 := fun c => h (by simpa using (ZMod.isUnit_iff_coprime a.val 4).2 c)
    exact_mod_cast (show ∀ u : ZMod 4, ¬u.val.Coprime 4 → weight4 u = 0 by decide) a hc

/-- Proof from FVLT `copied_libs/FourCharacter.lean` that `χ₄` is nontrivial. -/
theorem chi4_ne_principal : chi4 ≠ 1 := by
  intro eqv
  have h := congrArg (fun χ : DirichletCharacter ℂ 4 => χ 3) eqv
  have unit : IsUnit (3 : ZMod 4) := by decide
  simp only [MulChar.one_apply unit] at h
  change (weight4 3 : ℂ) = 1 at h
  rw [show weight4 3 = -1 by decide] at h
  norm_num at h

/-- `L(χ₄, s)` is entire (`Differentiable ℂ`), providing the analytic `g` candidate for `ℚ(i)/ℚ`. -/
theorem chi4_LFunction_entire :
    Differentiable ℂ (DirichletCharacter.LFunction chi4) :=
  DirichletCharacter.differentiable_LFunction chi4_ne_principal

/-- Right-half-plane nonvanishing (`1 ≤ s.re`) of `L(χ₄, s)` from `FourCharacter.four_nonzero_on_one`. -/
theorem chi4_LFunction_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    DirichletCharacter.LFunction chi4 s ≠ 0 :=
  chi4.LFunction_ne_zero_of_one_le_re (Or.inl chi4_ne_principal) hs

#print axioms quotient_self
#print axioms compositum_of_le_or_ge
#print axioms chi4_ne_principal
#print axioms chi4_LFunction_entire
#print axioms chi4_LFunction_ne_zero_of_one_le_re

end Slot02
end AlpogeSlotExperiment
