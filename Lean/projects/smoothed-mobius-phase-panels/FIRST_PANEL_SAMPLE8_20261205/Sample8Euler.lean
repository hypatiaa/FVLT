import Sample8Anchor
import FirstSampleGridExp

/-! Rational rectangle for the Euler factor at the sample-8 anchor. -/

open Lean Elab Term Meta BSN Enclosure

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstPanel.Sample8

open Complex FirstSample

private def reNum : ℕ := 996885007970071194189963489227714994920101432840
private def imNum : ℕ := 3000175332798515898093313296176029020616639171213691073677964
private def anchorDenom : ℕ := 10^48

private meta def eulerNear : MetaM CNear := do
  let D := 10^23
  let a ← BSN.evalNat (mkConst ``reNum)
  let t ← BSN.evalNat (mkConst ``imNum)
  let q ← BSN.evalNat (mkConst ``anchorDenom)
  let L ← mkLogNear 3 (10^42)
  let phase ← mulNear (← mkConstNear t q) L
  let ampArg ← negNear (← mulNear (← mkConstNear a q) L)
  let amp ← mkGridExpImageNear ampArg D
  let c ← mkCosImageNear phase D
  let s ← mkSinImageNear phase D
  return {
    re := ← subNear (← mkConstNear 1 1) (← mulNear amp c)
    im := ← mulNear amp s }

elab "sample8EulerReNear%" : term => return (← eulerNear).re.proof
elab "sample8EulerImNear%" : term => return (← eulerNear).im.proof

private theorem anchor_cpow_three : (3 : ℂ)^(-anchor) =
    Complex.exp (((-(anchor.re * Real.log 3) : ℝ) : ℂ) +
      ((-(anchor.im * Real.log 3) : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (3 : ℂ) ≠ 0),
    show Complex.log (3 : ℂ) = ((Real.log 3 : ℝ) : ℂ) by simp]
  congr 1
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;> ring

private theorem factor_re : (eulerThree anchor).re =
    1 - Real.exp (-(anchor.re * Real.log 3)) * Real.cos (anchor.im * Real.log 3) := by
  rw [eulerThree, anchor_cpow_three, Complex.sub_re, Complex.exp_re]
  simp only [Complex.one_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
    sub_zero, add_zero, zero_add, mul_one, Real.cos_neg]

private theorem factor_im : (eulerThree anchor).im =
    Real.exp (-(anchor.re * Real.log 3)) * Real.sin (anchor.im * Real.log 3) := by
  rw [eulerThree, anchor_cpow_three, Complex.sub_im, Complex.exp_im]
  simp only [Complex.one_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
    sub_zero, add_zero, zero_add, mul_one, Real.sin_neg]
  ring

theorem euler_anchor_box :
    (1.245699366987975 : ℝ) ≤ (eulerThree anchor).re ∧
    (eulerThree anchor).re ≤ 1.245699366987977 ∧
    (-0.226949383148952 : ℝ) ≤ (eulerThree anchor).im ∧
    (eulerThree anchor).im ≤ -0.226949383148950 := by
  obtain ⟨hr₁, hr₂⟩ := abs_le.mp (sample8EulerReNear%)
  obtain ⟨hi₁, hi₂⟩ := abs_le.mp (sample8EulerImNear%)
  norm_num [Enclosure.sfrac] at hr₁ hr₂ hi₁ hi₂
  rw [factor_re, factor_im]
  norm_num [anchor]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end FVLT.PhaseAwarePanels.FirstPanel.Sample8
