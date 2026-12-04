import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Ring

/-!
# Vacuum contraction for normal-ordered boson modes

Use the rational polynomial Fock space with vacuum `1`. A creation operator is
multiplication by `X j`, and its annihilation partner is `j • pderiv j`.
The constant coefficient is the vacuum readout.
-/

noncomputable section

open scoped BigOperators
open Finset MvPolynomial

namespace FVLT.VacuumOperators

abbrev Fock := MvPolynomial ℕ ℚ

def vacuum : Fock := 1

def create (j : ℕ) : Fock →ₗ[ℚ] Fock :=
  LinearMap.mulLeft ℚ (X j)

def annihilate (j : ℕ) : Fock →ₗ[ℚ] Fock :=
  (j : ℚ) • (pderiv j).toLinearMap

def oscillator (n : ℤ) : Fock →ₗ[ℚ] Fock :=
  if n < 0 then create n.natAbs
  else if n = 0 then 0
  else annihilate n.natAbs

@[simp] theorem oscillator_zero : oscillator 0 = 0 := by
  simp [oscillator]

theorem oscillator_pos (j : ℕ) (hj : 0 < j) : oscillator (j : ℤ) = annihilate j := by
  rw [oscillator, ite_eq_right (show ¬ (j : ℤ) < 0 by omega),
    ite_eq_right (show (j : ℤ) ≠ 0 by omega)]; simp

theorem oscillator_neg (j : ℕ) (hj : 0 < j) : oscillator (-(j : ℤ)) = create j := by
  rw [oscillator, ite_eq_left (show -(j : ℤ) < 0 by omega)]; simp

@[simp] theorem create_apply (j : ℕ) (v : Fock) : create j v = X j * v := rfl

@[simp] theorem annihilate_apply (j : ℕ) (v : Fock) :
    annihilate j v = (j : ℚ) • pderiv j v := rfl

@[simp] theorem annihilate_vacuum (j : ℕ) : annihilate j vacuum = 0 := by
  simp [vacuum]

theorem normalOrdered_mixed_vacuum (i j : ℕ) : create i (annihilate j vacuum) = 0 := by
  rw [annihilate_vacuum, map_zero]

theorem normalOrdered_mixed_readout (i j : ℕ) (v : Fock) :
    constantCoeff (create i (annihilate j v)) = 0 := by
  simp

private theorem derivative_X (i k : ℕ) :
    pderiv i (X k : Fock) = if k = i then 1 else 0 := by
  simp [pderiv_X, Pi.single_apply]

theorem double_annihilation (i j k l : ℕ) :
    annihilate i (annihilate j (X k * X l)) =
      (if k = i ∧ l = j then ((i : ℚ) * j) • (1 : Fock) else 0) +
      (if k = j ∧ l = i then ((i : ℚ) * j) • (1 : Fock) else 0) := by
  simp only [annihilate_apply, pderiv_mul, derivative_X, map_add, map_smul,
    smul_add, smul_smul]
  split_ifs <;> simp_all [mul_comm]

/-- The ordered positive labels in the opposite-sign creation and removal sums. -/
def pairs (m : ℕ) (keep : ℕ → Prop) [DecidablePred keep] : Finset ℕ :=
  (Ioo 0 m).filter fun i => keep i ∧ keep (m - i)

def pairCreation (m : ℕ) (keep : ℕ → Prop) [DecidablePred keep] :
    Fock →ₗ[ℚ] Fock :=
  (1 / 2 : ℚ) • ∑ i ∈ pairs m keep, (create i).comp (create (m - i))

def pairRemoval (m : ℕ) (keep : ℕ → Prop) [DecidablePred keep] :
    Fock →ₗ[ℚ] Fock :=
  (1 / 2 : ℚ) • ∑ i ∈ pairs m keep, (annihilate i).comp (annihilate (m - i))

@[simp] theorem pairRemoval_vacuum (m : ℕ) (keep : ℕ → Prop)
    [DecidablePred keep] : pairRemoval m keep vacuum = 0 := by
  simp only [pairRemoval, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    annihilate_vacuum, map_zero, sum_const_zero, smul_zero]

private theorem pair_complement_mem {m i : ℕ} {keep : ℕ → Prop} [DecidablePred keep]
    (hi : i ∈ pairs m keep) : m - i ∈ pairs m keep := by
  simp only [pairs, mem_filter, mem_Ioo] at hi ⊢
  have hmi : m - (m - i) = i := by omega
  rw [hmi]
  exact ⟨⟨by omega, by omega⟩, hi.2.2, hi.2.1⟩

private theorem double_annihilation_pair {m i k : ℕ} (hi : i ≤ m) (hk : k ≤ m) :
    annihilate i (annihilate (m - i) (X k * X (m - k))) =
      (if k = i then ((i : ℚ) * (m - i : ℕ)) • (1 : Fock) else 0) +
      (if k = m - i then ((i : ℚ) * (m - i : ℕ)) • (1 : Fock) else 0) := by
  rw [double_annihilation]
  have hdirect : (k = i ∧ m - k = m - i) ↔ k = i :=
    ⟨And.left, fun h => ⟨h, by rw [h]⟩⟩
  have hcross : (k = m - i ∧ m - k = i) ↔ k = m - i :=
    ⟨And.left, fun h => ⟨h, by omega⟩⟩
  simp only [hdirect, hcross]

theorem pairRemoval_pairCreation_vacuum (m : ℕ) (keep : ℕ → Prop)
    [DecidablePred keep] :
    pairRemoval m keep (pairCreation m keep vacuum) =
      ((1 / 2 : ℚ) * ∑ i ∈ pairs m keep, (i : ℚ) * (m - i : ℕ)) • vacuum := by
  let weight (i : ℕ) : ℚ := (i : ℚ) * (m - i : ℕ)
  have hle {i : ℕ} (hi : i ∈ pairs m keep) : i ≤ m :=
    (mem_Ioo.mp (mem_filter.mp hi).1).2.le
  have inner (i : ℕ) (hi : i ∈ pairs m keep) :
      (∑ k ∈ pairs m keep, annihilate i (annihilate (m - i) (X k * X (m - k)))) =
        (weight i + weight i) • vacuum := by
    calc
      _ = ∑ k ∈ pairs m keep, (
          (if k = i then weight i • vacuum else 0) +
          (if k = m - i then weight i • vacuum else 0)) := by
            apply sum_congr rfl
            intro k hk
            exact double_annihilation_pair (hle hi) (hle hk)
      _ = _ := by
        rw [sum_add_distrib, sum_ite_eq', sum_ite_eq',
          ite_eq_left hi, ite_eq_left (pair_complement_mem hi), add_smul]
  calc
    _ = (1 / 2 : ℚ) • ∑ i ∈ pairs m keep, (1 / 2 : ℚ) •
        ∑ k ∈ pairs m keep, annihilate i (annihilate (m - i) (X k * X (m - k))) := by
          simp only [pairRemoval, pairCreation, LinearMap.smul_apply, LinearMap.sum_apply,
            LinearMap.comp_apply]
          simp only [map_smul, map_sum, create_apply, vacuum, mul_one]
    _ = (1 / 2 : ℚ) • ∑ i ∈ pairs m keep, weight i • vacuum := by
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [inner i hi, smul_smul]
      have h : (1 / 2 : ℚ) * (weight i + weight i) = weight i := by ring
      rw [h]
    _ = _ := by
      rw [← Finset.sum_smul, smul_smul]

theorem vacuum_contraction (m : ℕ) (keep : ℕ → Prop) [DecidablePred keep] :
    constantCoeff (pairRemoval m keep (pairCreation m keep vacuum)) =
      (1 / 2 : ℚ) * ∑ i ∈ pairs m keep, (i : ℚ) * (m - i : ℕ) := by
  rw [pairRemoval_pairCreation_vacuum]
  simp [vacuum, MvPolynomial.smul_eq_C_mul]

/-- Labels of mixed terms retained below the cutoff. The positive label `i`
is the smaller of the creation and annihilation labels. -/
def mixedLabels (cutoff m : ℕ) (keep : ℕ → Prop) [DecidablePred keep] : Finset ℕ :=
  (Ioo 0 cutoff).filter fun i => keep i ∧ keep (m + i)

/-- The positive mode uses the full removal sum and the mixed terms below the cutoff. -/
def positiveMode (cutoff m : ℕ) (keep : ℕ → Prop) [DecidablePred keep] :
    Fock →ₗ[ℚ] Fock :=
  pairRemoval m keep +
    ∑ i ∈ mixedLabels cutoff m keep, (create i).comp (annihilate (m + i))

/-- The negative mode uses the full creation sum and the mixed terms below the cutoff. -/
def negativeMode (cutoff m : ℕ) (keep : ℕ → Prop) [DecidablePred keep] :
    Fock →ₗ[ℚ] Fock :=
  pairCreation m keep +
    ∑ i ∈ mixedLabels cutoff m keep, (create (m + i)).comp (annihilate i)

theorem positiveMode_vacuum (cutoff m : ℕ) (keep : ℕ → Prop) [DecidablePred keep] :
    positiveMode cutoff m keep vacuum = 0 := by
  simp only [positiveMode, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    pairRemoval_vacuum, normalOrdered_mixed_vacuum, sum_const_zero, add_zero]

theorem negativeMode_vacuum (cutoff m : ℕ) (keep : ℕ → Prop) [DecidablePred keep] :
    negativeMode cutoff m keep vacuum = pairCreation m keep vacuum := by
  simp only [negativeMode, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    normalOrdered_mixed_vacuum, sum_const_zero, add_zero]

theorem positiveMode_readout (cutoff m : ℕ) (keep : ℕ → Prop) [DecidablePred keep]
    (v : Fock) :
    constantCoeff (positiveMode cutoff m keep v) = constantCoeff (pairRemoval m keep v) := by
  simp only [positiveMode, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    map_add, map_sum, normalOrdered_mixed_readout, sum_const_zero, add_zero]

/-- The mixed terms contribute zero, so this readout is independent of their cutoff. -/
theorem vacuum_commutator (cutoff m : ℕ) (keep : ℕ → Prop) [DecidablePred keep] :
    constantCoeff
      (positiveMode cutoff m keep (negativeMode cutoff m keep vacuum) -
       negativeMode cutoff m keep (positiveMode cutoff m keep vacuum)) =
      (1 / 2 : ℚ) * ∑ i ∈ pairs m keep, (i : ℚ) * (m - i : ℕ) := by
  rw [positiveMode_vacuum, negativeMode_vacuum, map_zero, sub_zero,
    positiveMode_readout, vacuum_contraction]

private theorem pairs_one (keep : ℕ → Prop) [DecidablePred keep] : pairs 1 keep = ∅ := by
  ext i
  simp only [pairs, mem_filter, mem_Ioo, notMem_empty, iff_false]
  omega

/-- The mode `L₁` lowers label `j + 1` to `j` with oscillator weight `j + 1`. -/
theorem positiveMode_one_X_succ {cutoff j : ℕ} (hj : 0 < j) (hcut : j < cutoff) :
    positiveMode cutoff 1 (fun _ => True) (X (j + 1)) =
      ((j + 1 : ℕ) : ℚ) • (X j : Fock) := by
  simp only [positiveMode, pairRemoval, pairs_one, sum_empty, smul_zero, zero_add,
    LinearMap.sum_apply, LinearMap.comp_apply]
  rw [sum_eq_single j]
  · simp [Nat.add_comm]
  · intro i _ hi
    have h : j + 1 ≠ 1 + i := by omega
    simp [h]
  · intro h
    exact (h (by simp [mixedLabels, hj, hcut])).elim

/-- The mode `L₋₁` raises label `j` to `j + 1` with oscillator weight `j`. -/
theorem negativeMode_one_X {cutoff j : ℕ} (hj : 0 < j) (hcut : j < cutoff) :
    negativeMode cutoff 1 (fun _ => True) (X j) =
      (j : ℚ) • (X (j + 1) : Fock) := by
  simp only [negativeMode, pairCreation, pairs_one, sum_empty, smul_zero, zero_add,
    LinearMap.sum_apply, LinearMap.comp_apply]
  rw [sum_eq_single j]
  · simp [Nat.add_comm]
  · intro i _ hi
    simp [Ne.symm hi]
  · intro h
    exact (h (by simp [mixedLabels, hj, hcut])).elim

end FVLT.VacuumOperators
