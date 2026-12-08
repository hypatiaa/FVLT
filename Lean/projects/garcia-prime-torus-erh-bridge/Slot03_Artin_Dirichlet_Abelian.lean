import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import ArtinHolomorphy

/-!
# Slot 03: Abelian (1D) Case of `ArtinHolomorphy` — Entire `DirichletCharacter.LFunction`

Proves the 1-dimensional abelian analytic continuation (`Differentiable ℂ (DirichletCharacter.LFunction χ)`)
and right-half-plane anchor bound (`2 ≤ s.re → ‖LFunction χ s - 1‖ ≤ 3 / 4`) for every nontrivial
Dirichlet character `χ ≠ 1`.

Explicit boundary: identifying `ArtinHolomorphy.IsEulerFactor` for a 1D abelian Galois
representation `ρ : Representation ℂ (L ≃ₐ[K] L) V` (via Artin reciprocity / class field theory)
with `DirichletCharacter.LFunction χ` remains an open bridge item (Artin reciprocity is not
instantiated in Mathlib `v36` here).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AlpogeSlotExperiment
namespace Slot03

open Complex

/-- For any nontrivial Dirichlet character `χ : DirichletCharacter ℂ N`, its completed/analytic
`L`-function is entire (`Differentiable ℂ`), matching the 1D abelian case of
`ArtinHolomorphy.ArtinConjecture`. -/
theorem nontrivial_dirichlet_LFunction_entire
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    Differentiable ℂ (DirichletCharacter.LFunction χ) :=
  DirichletCharacter.differentiable_LFunction hχ

/-- Right-half-plane nonvanishing (`1 ≤ s.re`) for any nontrivial Dirichlet `L`-function. -/
theorem nontrivial_dirichlet_LFunction_ne_zero_of_one_le_re
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 ≤ s.re) :
    DirichletCharacter.LFunction χ s ≠ 0 :=
  χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hs

/-- Reference-anchor bound in `2 ≤ s.re` matching the principal/fixed-character band bound
(`‖L(χ, s) - 1‖ ≤ ∑'_{n ≥ 2} n^{-2} = π²/6 - 1 ≤ 3/4`). -/
theorem anchor_LFunction_sub_one
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 2 ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s - 1‖ ≤ 3 / 4 := by
  let f : ℕ → ℂ := fun n => χ (n : ZMod N)
  let a := LSeries.term f s
  let b (n : ℕ) : ℝ := 1 / (n : ℝ) ^ 2
  have hs' : 1 < s.re := by linarith
  have ha : Summable a := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs'
  have hb : HasSum b (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hsum : (∑' n : ℕ, a (n + 2)) = DirichletCharacter.LFunction χ s - 1 := by
    apply eq_sub_of_add_eq
    rw [add_comm, DirichletCharacter.LFunction_eq_LSeries χ hs']
    change 1 + (∑' n : ℕ, a (n + 2)) = ∑' n : ℕ, a n
    simpa [Finset.sum_range_succ, a, f] using ha.sum_add_tsum_nat_add 2
  have hsumB : (∑' n : ℕ, b (n + 2)) = Real.pi ^ 2 / 6 - 1 := by
    apply eq_sub_of_add_eq
    rw [add_comm, ← hb.tsum_eq]
    simpa [Finset.sum_range_succ, b] using hb.summable.sum_add_tsum_nat_add 2
  have hle (n : ℕ) : ‖a (n + 2)‖ ≤ b (n + 2) := by
    calc
      _ ≤ ‖LSeries.term f 2 (n + 2)‖ :=
        LSeries.norm_term_le_of_re_le_re f (by simpa using hs) _
      _ ≤ _ := by
        rw [LSeries.norm_term_eq]
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, re_ofNat,
          Real.rpow_two, b]
        exact div_le_div_of_nonneg_right (χ.norm_le_one _) (sq_nonneg _)
  have haTail : Summable (fun n : ℕ => ‖a (n + 2)‖) := (summable_nat_add_iff 2).mpr ha.norm
  have hbTail : Summable (fun n : ℕ => b (n + 2)) := (summable_nat_add_iff 2).mpr hb.summable
  rw [← hsum]
  refine (norm_tsum_le_tsum_norm haTail).trans ((haTail.tsum_mono hbTail hle).trans ?_)
  rw [hsumB]
  nlinarith [Real.pi_lt_d2, Real.pi_pos, mul_self_le_mul_self Real.pi_pos.le Real.pi_lt_d2.le]

#print axioms nontrivial_dirichlet_LFunction_entire
#print axioms nontrivial_dirichlet_LFunction_ne_zero_of_one_le_re
#print axioms anchor_LFunction_sub_one

end Slot03
end AlpogeSlotExperiment
