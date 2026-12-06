import FirstSampleAnalytic
import Enclosure.BinarySplit.Tactic.Enclosures
import Mathlib.Analysis.Complex.Liouville

/-! Rational anchoring for the first circle sample to the left of `Re s = 1`. -/

open Lean Elab Term Meta BSN Enclosure

private meta def sample8TrigNear (cosine : Bool) : MetaM Expr := do
  let D := 10^55
  let x ← mulNear (← mkConstNear 4 9) (← mkPiNear D)
  let result ← if cosine then mkCosImageNear x D else mkSinImageNear x D
  return result.proof

elab "sample8CosNear%" : term => sample8TrigNear true
elab "sample8SinNear%" : term => sample8TrigNear false

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstPanel.Sample8

open Complex Metric Set

def actual : ℂ := samplePoint 8

def anchor : ℂ := ⟨996885007970071194189963489227714994920101432840 / 10^48,
  3000175332798515898093313296176029020616639171213691073677964 / 10^48⟩

def actualBox : Prop :=
  (7077474942 : ℝ) / 10^10 ≤ (principalThree actual).re ∧
  (principalThree actual).re ≤ 7077474943 / 10^10 ∧
  (758678463 : ℝ) / 10^10 ≤ (principalThree actual).im ∧
  (principalThree actual).im ≤ 758678464 / 10^10

def anchorBox : Prop :=
  (7077474942 : ℝ) / 10^10 + 1 / 10^18 ≤ (principalThree anchor).re ∧
  (principalThree anchor).re ≤ 7077474943 / 10^10 - 1 / 10^18 ∧
  (758678463 : ℝ) / 10^10 + 1 / 10^18 ≤ (principalThree anchor).im ∧
  (principalThree anchor).im ≤ 758678464 / 10^10 - 1 / 10^18

theorem actual_eq : actual = center + (27 / 100 : ℂ) *
    Complex.exp (((4 * Real.pi / 9 : ℝ) : ℂ) * Complex.I) := by
  unfold actual samplePoint
  congr 3
  push_cast
  norm_num
  ring

private theorem trig_angle : Enclosure.sfrac false 4 9 * Real.pi = 4 * Real.pi / 9 := by
  norm_num [Enclosure.sfrac]
  ring

private theorem anchor_re_error : |actual.re - anchor.re| ≤ (1 / 10^48 : ℝ) := by
  obtain ⟨hl, hu⟩ := abs_le.mp (sample8CosNear%)
  rw [trig_angle] at hl hu
  norm_num [Enclosure.sfrac] at hl hu
  rw [actual_eq, abs_le]
  rw [show (27 / 100 : ℂ) = ((27 / 100 : ℝ) : ℂ) by norm_num]
  simp only [center, anchor, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  constructor <;> linarith

private theorem anchor_im_error : |actual.im - anchor.im| ≤ (1 / 10^48 : ℝ) := by
  obtain ⟨hl, hu⟩ := abs_le.mp (sample8SinNear%)
  rw [trig_angle] at hl hu
  norm_num [Enclosure.sfrac] at hl hu
  rw [actual_eq, abs_le]
  rw [show (27 / 100 : ℂ) = ((27 / 100 : ℝ) : ℂ) by norm_num]
  simp only [center, anchor, height, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, Complex.exp_ofReal_mul_I_im]
  constructor <;> linarith

/-- The anchor encloses the actual trigonometric point, below the line `Re s = 1`. -/
theorem actual_near_anchor : ‖actual - anchor‖ ≤ (2 / 10^48 : ℝ) := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  linarith [anchor_re_error, anchor_im_error]

theorem actual_re_lt_one : actual.re < 1 := by
  have hu := (abs_le.mp anchor_re_error).2
  norm_num [anchor] at hu
  linarith

private theorem ball_coordinates {z : ℂ} (hz : z ∈ closedBall anchor (1 / 10 : ℝ)) :
    (1 / 2 : ℝ) ≤ z.re ∧ 2 ≤ z.im ∧ ‖z‖ ≤ 3500000000000 := by
  have hb : ‖z - anchor‖ ≤ (1 / 10 : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hr := abs_le.mp ((Complex.abs_re_le_norm _).trans hb)
  have hi := abs_le.mp ((Complex.abs_im_le_norm _).trans hb)
  have ha : ‖anchor‖ ≤ (3400000000000 : ℝ) := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    norm_num [anchor]
  have hnorm := (norm_sub_norm_le z anchor).trans hb
  norm_num [anchor, Complex.sub_re, Complex.sub_im] at hr hi
  exact ⟨by linarith [hr.1], by linarith [hi.1], by linarith⟩

private theorem norm_zeta_on_anchor_ball {z : ℂ} (hz : z ∈ closedBall anchor (1 / 10 : ℝ)) :
    ‖riemannZeta z‖ ≤ (10^25 : ℝ) := by
  obtain ⟨hr, hi, hn⟩ := ball_coordinates hz
  have hsep : 1 ≤ ‖z - 1‖ := by
    have h := Complex.abs_im_le_norm (z - 1)
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at h
    exact (by linarith : (1 : ℝ) ≤ z.im).trans ((le_abs_self _).trans h)
  have hz1 : z ≠ 1 := by
    intro hz1
    norm_num [hz1] at hsep
  have hA : ‖zetaApproximant z 0 1‖ ≤ 2 := by
    have hrecip : ‖(1 : ℂ) / (z - 1)‖ ≤ 1 := by
      rw [norm_div, norm_one]
      exact div_le_one (by positivity : 0 < ‖z-1‖) |>.mpr hsep
    have hs : zetaApproximant z 0 1 = (1 : ℂ) / (z-1) + 1 / 2 := by
      norm_num [zetaApproximant, Complex.one_cpow]
    rw [hs]
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num [norm_div]
    exact (norm_add_le _ _).trans (by rw [hhalf]; linarith)
  have hplus : ‖z + 1‖ ≤ (4000000000000 : ℝ) :=
    (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hR := norm_zetaRemainder_le z 0 1 (by decide) (by norm_num; linarith)
  norm_num [zetaRemainderBound, bernoulli_two, ascPochhammer_one,
    Polynomial.eval_X, Complex.one_cpow, norm_mul] at hR
  have hzre : (1 : ℝ) ≤ z.re + 1 := by linarith
  have hR' : ‖zetaRemainder z 0 1‖ ≤ (9 * 10^24 : ℝ) := by
    refine hR.trans ?_
    calc
      _ ≤ (4000000000000 : ℝ) / 1 * ((1 / 12 : ℝ) * 4000000000000) := by
        gcongr <;> linarith
      _ ≤ (9 * 10^24 : ℝ) := by norm_num
  rw [riemannZeta_eq_approximant_add_remainder z 0 1 (by decide) (by norm_num; linarith) hz1]
  exact (norm_add_le _ _).trans ((add_le_add hA hR').trans (by norm_num))

private theorem norm_principal_on_anchor_ball {z : ℂ}
    (hz : z ∈ closedBall anchor (1 / 10 : ℝ)) : ‖principalThree z‖ ≤ (2 * 10^25 : ℝ) := by
  have hpow : ‖(3 : ℂ)^(-z)‖ ≤ 1 := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith [(ball_coordinates hz).1])
  have hf : ‖1 - (3 : ℂ)^(-z)‖ ≤ 2 := by
    have h := norm_sub_le (1 : ℂ) ((3 : ℂ)^(-z))
    rw [norm_one] at h
    linarith
  rw [principalThree, norm_mul]
  exact mul_le_mul hf (norm_zeta_on_anchor_ball hz) (norm_nonneg _) (by positivity)

private theorem principal_differentiable {z : ℂ} (hz : z ∈ closedBall anchor (1 / 10 : ℝ)) :
    DifferentiableAt ℂ principalThree z := by
  have hz1 : z ≠ 1 := by
    intro h
    have hi := (ball_coordinates hz).2.1
    norm_num [h] at hi
  unfold principalThree
  exact ((differentiableAt_const (1 : ℂ)).sub
    (differentiableAt_id.neg.const_cpow (Or.inl (by norm_num : (3 : ℂ) ≠ 0)))).mul
    (differentiableAt_riemannZeta hz1)

private theorem small_ball_in_big {x z : ℂ} (hx : x ∈ closedBall anchor (1 / 20 : ℝ))
    (hz : z ∈ closedBall x (1 / 20 : ℝ)) : z ∈ closedBall anchor (1 / 10 : ℝ) := by
  rw [mem_closedBall] at hx hz ⊢
  exact (dist_triangle z x anchor).trans (by linarith)

private theorem derivative_on_small_ball {x : ℂ} (hx : x ∈ closedBall anchor (1 / 20 : ℝ)) :
    ‖deriv principalThree x‖ ≤ (4 * 10^26 : ℝ) := by
  have hd : DifferentiableOn ℂ principalThree (closedBall x (1 / 20 : ℝ)) :=
    fun z hz => (principal_differentiable (small_ball_in_big hx hz)).differentiableWithinAt
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (c := x) (R := 1 / 20) (C := 2 * 10^25) (by norm_num)
    (hd.mono closure_ball_subset_closedBall |>.diffContOnCl)
    (fun z hz => norm_principal_on_anchor_ball (small_ball_in_big hx (sphere_subset_closedBall hz)))
  norm_num at h ⊢
  exact h

/-- An enclosure at the rational anchor transfers to the actual Sage sample. -/
theorem anchor_value_error : ‖principalThree actual - principalThree anchor‖ ≤ (1 / 10^18 : ℝ) := by
  have ha : anchor ∈ closedBall anchor (1 / 20 : ℝ) := mem_closedBall_self (by norm_num)
  have hb : actual ∈ closedBall anchor (1 / 20 : ℝ) := by
    rw [mem_closedBall, dist_eq_norm]
    exact actual_near_anchor.trans (by norm_num)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := principalThree) (C := 4 * 10^26)
    (fun x hx => principal_differentiable (small_ball_in_big hx (mem_closedBall_self (by norm_num))))
    (fun x hx => derivative_on_small_ball hx) (convex_closedBall anchor (1 / 20 : ℝ)) ha hb
  exact h.trans ((mul_le_mul_of_nonneg_left actual_near_anchor (by positivity)).trans (by norm_num))

theorem actualBox_of_anchorBox (h : anchorBox) : actualBox := by
  have hr := abs_le.mp ((Complex.abs_re_le_norm _).trans anchor_value_error)
  have hi := abs_le.mp ((Complex.abs_im_le_norm _).trans anchor_value_error)
  simp only [Complex.sub_re, Complex.sub_im] at hr hi
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by linarith [hr.1], by linarith [hr.2], by linarith [hi.1], by linarith [hi.2]⟩

/-- The rational anchor has the same short-sum length as the first circle sample. -/
theorem anchor_saddle :
    (691008 : ℝ)^2 ≤ anchor.im / (2 * Real.pi) ∧
      anchor.im / (2 * Real.pi) < (691009 : ℝ)^2 := by
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [le_div_iff₀ hpi, div_lt_iff₀ hpi]
  constructor <;> norm_num [anchor]
  · nlinarith [Real.pi_lt_d6]
  · nlinarith [Real.pi_gt_d6]

/-- The exact off-line decomposition at the anchor. It keeps both numeric contour corrections. -/
theorem anchor_rs : principalThree anchor =
    FirstSample.eulerThree anchor *
      (FirstSample.rsMain anchor 691008 + FirstSample.rsTail anchor 691008) := by
  have him : anchor.im ≠ 0 := by norm_num [anchor]
  unfold principalThree FirstSample.eulerThree
  rw [FirstSample.zeta_eq_rsMain_add_rsTail him 691008]

end FVLT.PhaseAwarePanels.FirstPanel.Sample8
