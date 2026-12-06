module

public import FirstSampleGridExp
public meta import FirstSampleGridExp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Shared phase and dyadic row certificates for both panel centres. -/

@[expose] public section

open Lean Elab Term Meta BSN Enclosure
open scoped BigOperators

namespace FVLT.PhaseAwarePanels.FirstPanel.SharedShorts

open FirstSample Complex

noncomputable def sigma : ℝ := sfrac false 19 20
noncomputable def height : ℝ := sfrac false 12000701331193 4

def dyadic : ℕ := 2^96
noncomputable def ordinate (reflected : Bool) : ℂ :=
  ⟨if reflected then 1 - sigma else sigma, height⟩

noncomputable def logN (n : ℕ) : ℝ := Real.log (sfrac false n 1)
noncomputable def amplitude (n : ℕ) : ℝ := Real.exp ((sfrac false 1 1 - sigma) * logN n)
noncomputable def scaledLog (n : ℕ) : ℝ := sfrac false 7 25 * logN n

/-- Coefficients in the normalized offset variable, before its powers are applied. -/
noncomputable def scaledMoment (reflected : Bool) (k : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc (1 : ℕ) 691008,
    (n : ℂ)^(-ordinate reflected) * (((scaledLog n)^k : ℝ) : ℂ) / ((k.factorial : ℝ) : ℂ)

noncomputable def phase (n : ℕ) : ℝ := height * logN n

noncomputable def component (reflected imag : Bool) (n : ℕ) : ℝ :=
  (if reflected then (amplitude n)⁻¹ else amplitude n * (sfrac false n 1)⁻¹) *
    (if imag then -Real.sin (phase n) else Real.cos (phase n))

theorem component_eq_power (n : ℕ) (hn : 1 ≤ n) (r i : Bool) :
    component r i n =
      if i then ((n : ℂ)^(-ordinate r)).im else ((n : ℂ)^(-ordinate r)).re := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hnR.ne'
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log hnR.le).symm
  have harg : Real.log (n : ℝ) * (-height) = -phase n := by
    simp [phase, logN, sfrac_false_div]
    ring
  have hparts (x : ℝ) :
      ((n : ℂ)^(-(⟨x, height⟩ : ℂ))).re = Real.exp (Real.log n * -x) * Real.cos (phase n) ∧
      ((n : ℂ)^(-(⟨x, height⟩ : ℂ))).im = Real.exp (Real.log n * -x) * (-Real.sin (phase n)) := by
    simp only [Complex.cpow_def_of_ne_zero hnC, hlog, Complex.exp_re, Complex.exp_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.neg_im, zero_mul, sub_zero, add_zero, harg, Real.cos_neg, Real.sin_neg]
    exact ⟨trivial, trivial⟩
  have hD : amplitude n * (sfrac false n 1)⁻¹ = Real.exp (Real.log n * -sigma) := by
    simp only [amplitude, logN, sfrac_false_div, Nat.cast_one, div_one]
    rw [show (Real.log (n : ℝ) * -sigma) = (1 - sigma) * Real.log n - Real.log n by ring,
      Real.exp_sub, Real.exp_log hnR, div_eq_mul_inv]
  have hR : (amplitude n)⁻¹ = Real.exp (Real.log n * -(1 - sigma)) := by
    rw [amplitude, ← Real.exp_neg]
    simp only [logN, sfrac_false_div, Nat.cast_one, div_one]
    congr 1
    ring
  cases r <;> cases i
  · simpa [component, ordinate, hD] using (hparts sigma).1.symm
  · simpa [component, ordinate, hD] using (hparts sigma).2.symm
  · simpa [component, ordinate, hR] using (hparts (1 - sigma)).1.symm
  · simpa [component, ordinate, hR] using (hparts (1 - sigma)).2.symm

/-- Nonnegative dyadic numerators. The four component numerators include a bias of two. -/
structure PhaseRow where
  ell : ℕ
  directRe : ℕ
  directIm : ℕ
  reflectedRe : ℕ
  reflectedIm : ℕ

def PhaseRow.numerator (row : PhaseRow) (reflected imag : Bool) : ℕ :=
  if reflected then (if imag then row.reflectedIm else row.reflectedRe)
  else if imag then row.directIm else row.directRe

structure PhaseRow.Valid (n : ℕ) (row : PhaseRow) : Prop where
  log : Real.IsNear (scaledLog n) false row.ell dyadic 2 dyadic
  directRe : Real.IsNear (sfrac false 2 1 + component false false n) false row.directRe dyadic 2 dyadic
  directIm : Real.IsNear (sfrac false 2 1 + component false true n) false row.directIm dyadic 2 dyadic
  reflectedRe : Real.IsNear (sfrac false 2 1 + component true false n) false row.reflectedRe dyadic 2 dyadic
  reflectedIm : Real.IsNear (sfrac false 2 1 + component true true n) false row.reflectedIm dyadic 2 dyadic
  ell_small : Nat.ble row.ell (6 * dyadic)
  directRe_small : Nat.ble row.directRe (4 * dyadic)
  directIm_small : Nat.ble row.directIm (4 * dyadic)
  reflectedRe_small : Nat.ble row.reflectedRe (4 * dyadic)
  reflectedIm_small : Nat.ble row.reflectedIm (4 * dyadic)

theorem PhaseRow.Valid.componentNear {n : ℕ} {row : PhaseRow} (h : row.Valid n) (r i : Bool) :
    |component r i n - ((row.numerator r i : ℝ) / dyadic - 2)| ≤ (2 : ℝ) / dyadic := by
  have convert (x : ℝ) (q : ℕ)
      (hx : Real.IsNear (sfrac false 2 1 + x) false q dyadic 2 dyadic) :
      |x - ((q : ℝ) / dyadic - 2)| ≤ (2 : ℝ) / dyadic := by
    change |sfrac false 2 1 + x - sfrac false q dyadic| ≤ (2 : ℝ) / dyadic at hx
    rw [sfrac_false_div, sfrac_false_div] at hx
    push_cast at hx
    rw [show x - ((q : ℝ) / dyadic - 2) = 2 / 1 + x - (q : ℝ) / dyadic by ring]
    exact hx
  cases r <;> cases i
  · exact convert _ _ h.directRe
  · exact convert _ _ h.directIm
  · exact convert _ _ h.reflectedRe
  · exact convert _ _ h.reflectedIm

theorem PhaseRow.Valid.numerator_small {n : ℕ} {row : PhaseRow} (h : row.Valid n) (r i : Bool) :
    row.numerator r i ≤ 4 * dyadic := by
  cases r <;> cases i
  · exact Nat.le_of_ble_eq_true h.directRe_small
  · exact Nat.le_of_ble_eq_true h.directIm_small
  · exact Nat.le_of_ble_eq_true h.reflectedRe_small
  · exact Nat.le_of_ble_eq_true h.reflectedIm_small

private meta def fixedGrid (B limit : ℕ) (value : RNear) : MetaM RNear := do
  unless !value.neg && value.cd > 0 && value.rd > 0 do
    throwError "expected a nonnegative centre and positive denominators"
  let numerator := value.cn * B / value.cd
  unless numerator ≤ limit * B do throwError "fixed-point centre exceeds {limit}"
  let error := value.cn * B - numerator * value.cd
  unless error * value.rd + value.rn * B * value.cd ≤ 2 * value.rd * value.cd do
    throwError "dyadic rounding exceeds two units at scale {B}"
  mkRecentreNear value numerator B 2 B

/-- Check both amplitudes and one common phase, using one logarithm for all five outputs. -/
meta def buildPhaseRow (n : ℕ) : MetaM (Array ℕ × Expr × Expr) := do
  let D := 2^113
  let B ← BSN.evalNat (mkConst ``dyadic)
  let logD := D * 10^15
  let ln ← mkLogNearOf n 1 logD logD
  let arg ← mulNear (← mkConstNear 12000701331193 4) ln
  let c ← mkCosImageNear arg D
  let ms ← negNear (← mkSinImageNear arg D)
  let b ← subNear (← mkConstNear 1 1) (← mkConstNear 19 20)
  let a ← mkGridExpImageNear (← mulNear b ln) (D * 8)
  let direct ← mulNear a (← mkInvImageNear (← mkConstNear n 1) (D * 8))
  let reflected ← mkInvImageNear a (D * 8)
  let bias ← mkConstNear 2 1
  let values ← #[← mulNear (← mkConstNear 7 25) ln,
    ← addNear bias (← mulNear direct c), ← addNear bias (← mulNear direct ms),
    ← addNear bias (← mulNear reflected c), ← addNear bias (← mulNear reflected ms)]
    |>.mapIdxM fun k row => fixedGrid B (if k == 0 then 6 else 4) row
  let nums := values.map (·.cn)
  let data := mkAppN (mkConst ``PhaseRow.mk) (nums.map natLitShared)
  let check := mkAppN (mkConst ``PhaseRow.Valid.mk)
    (#[natLitShared n, data] ++ values.map (·.proof) ++ Array.replicate 5 BSN.reflBoolTrue)
  return (nums, data, check)

elab "panelPhaseRow% " n:num : term => return (← buildPhaseRow n.getNat).2.2

end FVLT.PhaseAwarePanels.FirstPanel.SharedShorts

