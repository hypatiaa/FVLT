import NextPanelCauchyEnvelope
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Logic.Equiv.Fin.Basic

/-! Exact folded Taylor coefficients from the actual 36 samples of the first panel. -/

open scoped BigOperators Real
open Complex

noncomputable section

namespace FVLT.PhaseAwarePanels.NextPanel

def sampleRoot : ℂ := exp (2 * π * I / 36)

def sampleDFT (k : Fin 36) : ℂ :=
  (36 : ℂ)⁻¹ * ∑ j : Fin 36, principalThree (samplePoint j) / sampleRoot ^ (j.val * k.val)

private theorem root_primitive : IsPrimitiveRoot sampleRoot 36 :=
  Complex.isPrimitiveRoot_exp 36 (by decide)

private theorem root_norm : ‖sampleRoot‖ = 1 := by
  rw [sampleRoot, Complex.norm_exp]
  have h : ((2 * π * I / 36 : ℂ)).re = 0 := by
    norm_num [Complex.div_re, Complex.mul_re, Complex.mul_im]
  rw [h, Real.exp_zero]

private theorem sample_eq_root (j : Fin 36) :
    samplePoint j = center + (27 / 100 : ℂ) * sampleRoot ^ j.val := by
  rw [samplePoint, sampleRoot, ← Complex.exp_nat_mul]
  congr 3
  ring

private theorem sample_scaled (j : Fin 36) : scaled (samplePoint j) = sampleRoot ^ j.val := by
  rw [scaled, sample_eq_root, add_sub_cancel_left]
  push_cast
  ring

private theorem sample_radius (j : Fin 36) : ‖samplePoint j - center‖ ≤ (27 / 100 : ℝ) := by
  rw [sample_eq_root, add_sub_cancel_left, norm_mul, norm_pow, root_norm, one_pow, mul_one]
  norm_num [norm_div]

private theorem root_row_filter (k l : Fin 36) :
    (36 : ℂ)⁻¹ * (∑ j : Fin 36, sampleRoot ^ (j.val*l.val) / sampleRoot ^ (j.val*k.val)) =
      if k = l then 1 else 0 := by
  let z := sampleRoot ^ l.val / sampleRoot ^ k.val
  have hne : sampleRoot ≠ 0 := Complex.exp_ne_zero _
  have hchar (j : Fin 36) : sampleRoot ^ (j.val*l.val) / sampleRoot ^ (j.val*k.val) = z ^ j.val := by
    simp only [z, div_pow, ← pow_mul, Nat.mul_comm j.val l.val, Nat.mul_comm j.val k.val]
  have hpow (a : ℕ) : (sampleRoot ^ a)^36 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, root_primitive.pow_eq_one, one_pow]
  have hz : z ^ 36 = 1 := by simp only [z, div_pow, hpow, div_one]
  have heq : z = 1 ↔ k = l := by
    constructor
    · intro h
      have hh := (div_eq_one_iff_eq (pow_ne_zero k.val hne)).mp h
      exact (Fin.ext (root_primitive.pow_inj l.isLt k.isLt hh)).symm
    · rintro rfl
      exact div_self (pow_ne_zero _ hne)
  simp_rw [hchar]
  rw [Fin.sum_univ_eq_sum_range (fun j => z ^ j) 36]
  have h := circle_average_filter (m := 36) (by decide) hz
  simpa only [heq, Nat.cast_ofNat] using h

private theorem coeff_summable : Summable panelCauchyCoeff := by
  apply ((hasSum_geometric_of_lt_one (r := q) (by norm_num [q]) (by norm_num [q])).mul_left
    (50000000000 : ℝ)).summable.of_norm_bounded
  exact panelCauchyCoeff_bound

private theorem fold_as_series (l : Fin 36) :
    folded panelCauchyCoeff l.val = ∑' n : ℕ, panelCauchyCoeff (n*36 + l.val) := by
  have hs : Summable (fun n : ℕ => panelCauchyCoeff (n*36 + l.val)) :=
    coeff_summable.comp_injective (by
      intro a b h
      change a*36 + l.val = b*36 + l.val at h
      omega)
  simpa [folded, aliasTail, Nat.mul_comm, Nat.add_comm] using hs.sum_add_tsum_nat_add 1

private theorem sample_folded (j : Fin 36) :
    principalThree (samplePoint j) = ∑ l : Fin 36, folded panelCauchyCoeff l.val * sampleRoot ^ (j.val*l.val) := by
  let g : ℕ → ℂ := fun n => panelCauchyCoeff n * sampleRoot ^ (j.val*n)
  let e : ℕ ≃ Fin 36 × ℕ := (Nat.divModEquiv 36).trans (Equiv.prodComm ℕ (Fin 36))
  have hg : Summable g := coeff_summable.norm.of_norm_bounded (by
    intro n; simp [g, norm_pow, root_norm])
  have hsum : principalThree (samplePoint j) = ∑' n : ℕ, g n := by
    rw [panelCauchyCoeff_series ((sample_radius j).trans (by norm_num)), sample_scaled]
    simp only [g, pow_mul]
  rw [hsum, ← e.symm.tsum_eq g]
  change (∑' p : Fin 36 × ℕ, (g ∘ e.symm) p) = _
  rw [(hg.comp_injective e.symm.injective).tsum_prod, tsum_fintype]
  apply Finset.sum_congr rfl
  intro l hl
  rw [fold_as_series, ← tsum_mul_right]
  apply tsum_congr
  intro n
  change panelCauchyCoeff (n*36+l.val) * sampleRoot ^ (j.val*(n*36+l.val)) = _
  have hw : sampleRoot ^ (j.val*(n*36)) = 1 := by
    rw [show j.val * (n*36) = 36 * (j.val*n) by ring, pow_mul, root_primitive.pow_eq_one, one_pow]
  rw [Nat.mul_add, pow_add, hw, one_mul]

/-- Sampling the actual circular points recovers the exact aliased Taylor coefficients. -/
theorem sampleDFT_eq_folded (k : Fin 36) : sampleDFT k = folded panelCauchyCoeff k.val := by
  unfold sampleDFT
  simp_rw [sample_folded, Finset.sum_div, mul_div_assoc]
  rw [Finset.sum_comm, Finset.mul_sum]
  calc
    _ = ∑ l : Fin 36, folded panelCauchyCoeff l.val *
        ((36 : ℂ)⁻¹ * ∑ j : Fin 36, sampleRoot ^ (j.val*l.val) / sampleRoot ^ (j.val*k.val)) := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [← Finset.mul_sum]
      ring
    _ = _ := by simp [root_row_filter, mul_ite]

#print axioms sampleDFT_eq_folded

end FVLT.PhaseAwarePanels.NextPanel
