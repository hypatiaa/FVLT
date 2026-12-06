import NextPanelCauchyEnvelope
import FirstPanelSharedMoments
import Enclosure.BinarySplit.Tactic.Enclosures
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.FinCases

/-! Indexed rational anchors for all 36 actual first-panel sample points. -/

open Lean Elab Term Meta BSN Enclosure
open scoped BigOperators Real

noncomputable section

namespace FVLT.PhaseAwarePanels.NextPanel.PanelBatch

open Complex Metric Set

def denominator : ℕ := 10^48

def coordinates : Array (ℕ × ℕ) := #[
  (1220000000000000000000000000000000000000000000000, 3000175332798750000000000000000000000000000000000000000000000),
  (1215898093313296176029020616639171213691073677964, 3000175332798796885007970071194189963489227714994920101432840),
  (1203717007612195263694609504877677496882776196251, 3000175332798842345438697930557921906895964210086806032509229),
  (1183826859021798434626205256103292769537278709264, 3000175332798885000000000000000000000000000000000000000000000),
  (1156831999642124069504646015649962501962674763412, 3000175332798923552654615365618107113720674961126885041168736),
  (1123552654615365618107113720674961126885041168736, 3000175332798956831999642124069504646015649962501962674763412),
  (1085000000000000000000000000000000000000000000000, 3000175332798983826859021798434626205256103292769537278709264),
  (1042345438697930557921906895964210086806032509229, 3000175332799003717007612195263694609504877677496882776196251),
  (996885007970071194189963489227714994920101432840, 3000175332799015898093313296176029020616639171213691073677964),
  (950000000000000000000000000000000000000000000000, 3000175332799020000000000000000000000000000000000000000000000),
  (903114992029928805810036510772285005079898567160, 3000175332799015898093313296176029020616639171213691073677964),
  (857654561302069442078093104035789913193967490771, 3000175332799003717007612195263694609504877677496882776196251),
  (815000000000000000000000000000000000000000000000, 3000175332798983826859021798434626205256103292769537278709264),
  (776447345384634381892886279325038873114958831264, 3000175332798956831999642124069504646015649962501962674763412),
  (743168000357875930495353984350037498037325236588, 3000175332798923552654615365618107113720674961126885041168736),
  (716173140978201565373794743896707230462721290736, 3000175332798885000000000000000000000000000000000000000000000),
  (696282992387804736305390495122322503117223803749, 3000175332798842345438697930557921906895964210086806032509229),
  (684101906686703823970979383360828786308926322036, 3000175332798796885007970071194189963489227714994920101432840),
  (680000000000000000000000000000000000000000000000, 3000175332798750000000000000000000000000000000000000000000000),
  (684101906686703823970979383360828786308926322036, 3000175332798703114992029928805810036510772285005079898567160),
  (696282992387804736305390495122322503117223803749, 3000175332798657654561302069442078093104035789913193967490771),
  (716173140978201565373794743896707230462721290736, 3000175332798615000000000000000000000000000000000000000000000),
  (743168000357875930495353984350037498037325236588, 3000175332798576447345384634381892886279325038873114958831264),
  (776447345384634381892886279325038873114958831264, 3000175332798543168000357875930495353984350037498037325236588),
  (815000000000000000000000000000000000000000000000, 3000175332798516173140978201565373794743896707230462721290736),
  (857654561302069442078093104035789913193967490771, 3000175332798496282992387804736305390495122322503117223803749),
  (903114992029928805810036510772285005079898567160, 3000175332798484101906686703823970979383360828786308926322036),
  (950000000000000000000000000000000000000000000000, 3000175332798480000000000000000000000000000000000000000000000),
  (996885007970071194189963489227714994920101432840, 3000175332798484101906686703823970979383360828786308926322036),
  (1042345438697930557921906895964210086806032509229, 3000175332798496282992387804736305390495122322503117223803749),
  (1085000000000000000000000000000000000000000000000, 3000175332798516173140978201565373794743896707230462721290736),
  (1123552654615365618107113720674961126885041168736, 3000175332798543168000357875930495353984350037498037325236588),
  (1156831999642124069504646015649962501962674763412, 3000175332798576447345384634381892886279325038873114958831264),
  (1183826859021798434626205256103292769537278709264, 3000175332798615000000000000000000000000000000000000000000000),
  (1203717007612195263694609504877677496882776196251, 3000175332798657654561302069442078093104035789913193967490771),
  (1215898093313296176029020616639171213691073677964, 3000175332798703114992029928805810036510772285005079898567160)
]

def reNum (j : Fin 36) : ℕ := coordinates[j.val]!.1
def imNum (j : Fin 36) : ℕ := coordinates[j.val]!.2

def anchor (j : Fin 36) : ℂ :=
  ⟨(reNum j : ℝ)/denominator, (imNum j : ℝ)/denominator⟩

def reflectedAnchor (j : Fin 36) : ℂ := (starRingEnd ℂ) (1 - anchor j)

theorem anchor_re (j : Fin 36) : (anchor j).re = (reNum j : ℝ)/denominator := rfl

theorem anchor_im (j : Fin 36) : (anchor j).im = (imNum j : ℝ)/denominator := rfl

theorem reflected_re (j : Fin 36) : (reflectedAnchor j).re = 1 - (anchor j).re := by
  simp [reflectedAnchor, Complex.sub_re]

theorem reflected_im (j : Fin 36) : (reflectedAnchor j).im = (anchor j).im := by
  simp [reflectedAnchor, Complex.sub_im]

theorem anchor_rectangle (j : Fin 36) :
    (67/100 : ℝ) ≤ (anchor j).re ∧ (anchor j).re ≤ 123/100 ∧
    3000175332797 ≤ (anchor j).im ∧ (anchor j).im ≤ 3000175332800 := by
  fin_cases j <;> norm_num [anchor, reNum, imNum, denominator, coordinates]

def angle (j : ℕ) : ℝ := sfrac false j 18 * π

private meta def trigNear (j : ℕ) (sine : Bool) : MetaM Expr := do
  let D := 10^55
  let a ← mulNear (← mkConstNear j 18) (← mkPiNear D)
  let h ← if sine then mkSinImageNear a D else mkCosImageNear a D
  return h.proof

elab "nextPanelCosNear%" j:num : term => trigNear j.getNat false
elab "nextPanelSinNear%" j:num : term => trigNear j.getNat true

theorem sample_eq_angle (j : Fin 36) :
    samplePoint j = center + ((27/100 : ℝ) : ℂ) * exp ((angle j.val : ℂ) * I) := by
  unfold samplePoint angle
  rw [show (27/100 : ℂ) = ((27/100 : ℝ) : ℂ) by norm_num]
  congr 3
  norm_num [sfrac]
  ring

theorem sample_radius (j : Fin 36) : ‖samplePoint j - center‖ = (27/100 : ℝ) := by
  rw [sample_eq_angle, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num), Complex.norm_exp]
  simp [Complex.mul_re]

private theorem coord_subset {x a c b ε : ℝ} (h : |x-c| ≤ ε) :
    |a + (27/100 : ℝ)*x - b| ≤ (27/100 : ℝ)*ε + |a + (27/100 : ℝ)*c - b| := by
  rw [show a + (27/100 : ℝ)*x - b =
    (27/100 : ℝ)*(x-c) + (a + (27/100 : ℝ)*c-b) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 27/100)]
  gcongr

private theorem anchorRow (j : Fin 36) {cr ci er ei : ℝ}
    (hc : |Real.cos (angle j.val) - cr| ≤ er)
    (hi : |Real.sin (angle j.val) - ci| ≤ ei) :
    ‖samplePoint j - anchor j‖ ≤
      ((27/100 : ℝ)*er + |center.re + (27/100 : ℝ)*cr - (anchor j).re|) +
      ((27/100 : ℝ)*ei + |center.im + (27/100 : ℝ)*ci - (anchor j).im|) := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [sample_eq_angle j, Complex.sub_re, Complex.sub_im]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  exact add_le_add (coord_subset hc) (coord_subset hi)

theorem anchor_error (j : Fin 36) : ‖samplePoint j - anchor j‖ ≤ (2/10^48 : ℝ) := by
  fin_cases j
  · exact (anchorRow 0 (nextPanelCosNear% 0) (nextPanelSinNear% 0)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 1 (nextPanelCosNear% 1) (nextPanelSinNear% 1)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 2 (nextPanelCosNear% 2) (nextPanelSinNear% 2)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 3 (nextPanelCosNear% 3) (nextPanelSinNear% 3)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 4 (nextPanelCosNear% 4) (nextPanelSinNear% 4)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 5 (nextPanelCosNear% 5) (nextPanelSinNear% 5)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 6 (nextPanelCosNear% 6) (nextPanelSinNear% 6)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 7 (nextPanelCosNear% 7) (nextPanelSinNear% 7)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 8 (nextPanelCosNear% 8) (nextPanelSinNear% 8)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 9 (nextPanelCosNear% 9) (nextPanelSinNear% 9)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 10 (nextPanelCosNear% 10) (nextPanelSinNear% 10)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 11 (nextPanelCosNear% 11) (nextPanelSinNear% 11)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 12 (nextPanelCosNear% 12) (nextPanelSinNear% 12)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 13 (nextPanelCosNear% 13) (nextPanelSinNear% 13)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 14 (nextPanelCosNear% 14) (nextPanelSinNear% 14)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 15 (nextPanelCosNear% 15) (nextPanelSinNear% 15)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 16 (nextPanelCosNear% 16) (nextPanelSinNear% 16)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 17 (nextPanelCosNear% 17) (nextPanelSinNear% 17)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 18 (nextPanelCosNear% 18) (nextPanelSinNear% 18)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 19 (nextPanelCosNear% 19) (nextPanelSinNear% 19)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 20 (nextPanelCosNear% 20) (nextPanelSinNear% 20)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 21 (nextPanelCosNear% 21) (nextPanelSinNear% 21)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 22 (nextPanelCosNear% 22) (nextPanelSinNear% 22)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 23 (nextPanelCosNear% 23) (nextPanelSinNear% 23)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 24 (nextPanelCosNear% 24) (nextPanelSinNear% 24)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 25 (nextPanelCosNear% 25) (nextPanelSinNear% 25)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 26 (nextPanelCosNear% 26) (nextPanelSinNear% 26)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 27 (nextPanelCosNear% 27) (nextPanelSinNear% 27)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 28 (nextPanelCosNear% 28) (nextPanelSinNear% 28)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 29 (nextPanelCosNear% 29) (nextPanelSinNear% 29)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 30 (nextPanelCosNear% 30) (nextPanelSinNear% 30)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 31 (nextPanelCosNear% 31) (nextPanelSinNear% 31)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 32 (nextPanelCosNear% 32) (nextPanelSinNear% 32)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 33 (nextPanelCosNear% 33) (nextPanelSinNear% 33)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 34 (nextPanelCosNear% 34) (nextPanelSinNear% 34)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])
  · exact (anchorRow 35 (nextPanelCosNear% 35) (nextPanelSinNear% 35)).trans (by norm_num [anchor, reNum, imNum, coordinates, denominator, center, height, sfrac])

theorem anchor_radius (j : Fin 36) : ‖anchor j - center‖ ≤ (7/25 : ℝ) := by
  rw [show anchor j - center = (anchor j - samplePoint j) + (samplePoint j - center) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_sub_rev (anchor j), sample_radius]
  linarith [anchor_error j]

private theorem differentiable_on_large :
    DifferentiableOn ℂ principalThree (closedBall center (18/25 : ℝ)) := by
  intro s hs
  have hb : ‖s - center‖ ≤ (18/25 : ℝ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hs
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at hb
    have hh := (Complex.abs_im_le_norm (1-center)).trans hb
    norm_num [center,height,Complex.sub_im] at hh
  unfold principalThree
  exact (((differentiableAt_const (1 : ℂ)).sub
    (differentiableAt_id.neg.const_cpow (Or.inl (by norm_num : (3 : ℂ) ≠ 0)))).mul
    (differentiableAt_riemannZeta hs1)).differentiableWithinAt

private theorem small_in_large {x z : ℂ} (hx : x ∈ closedBall center (7/25 : ℝ))
    (hz : z ∈ closedBall x (1/10 : ℝ)) : z ∈ closedBall center (18/25 : ℝ) := by
  rw [mem_closedBall] at hx hz ⊢
  exact (dist_triangle z x center).trans (by linarith)

private theorem principal_differentiable_at {z : ℂ} (hz : z ∈ closedBall center (7/25 : ℝ)) :
    DifferentiableAt ℂ principalThree z := by
  apply (differentiable_on_large z (small_in_large hz (mem_closedBall_self (by norm_num)))).differentiableAt
  exact Filter.mem_of_superset (closedBall_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 10))
    (fun _ h => small_in_large hz h)

theorem anchor_value_error (j : Fin 36) :
    ‖principalThree (samplePoint j) - principalThree (anchor j)‖ ≤ (1/10^18 : ℝ) := by
  have ha : anchor j ∈ closedBall center (7/25 : ℝ) := by
    simpa [mem_closedBall, dist_eq_norm] using anchor_radius j
  have hs : samplePoint j ∈ closedBall center (7/25 : ℝ) := by
    rw [mem_closedBall, dist_eq_norm, sample_radius]
    norm_num
  have hderiv (x : ℂ) (hx : x ∈ closedBall center (7/25 : ℝ)) :
      ‖deriv principalThree x‖ ≤ (5*10^11 : ℝ) := by
    have hd : DifferentiableOn ℂ principalThree (closedBall x (1/10 : ℝ)) :=
      differentiable_on_large.mono (fun _ hz => small_in_large hx hz)
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (c := x) (R := 1/10) (C := 50000000000) (by norm_num)
      (hd.mono closure_ball_subset_closedBall |>.diffContOnCl)
      (fun z hz => principalThree_nextPanel_outer_norm (small_in_large hx (sphere_subset_closedBall hz)))
    norm_num at h ⊢
    exact h
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := principalThree) (C := 5*10^11)
    (fun _ hz => principal_differentiable_at hz) hderiv (convex_closedBall center _) ha hs
  exact h.trans ((mul_le_mul_of_nonneg_left (anchor_error j) (by positivity)).trans (by norm_num))

theorem anchor_rs (j : Fin 36) :
    principalThree (anchor j) = FirstSample.eulerThree (anchor j) *
      (FirstSample.rsMain (anchor j) 691008 + FirstSample.rsTail (anchor j) 691008) := by
  have hh := (anchor_rectangle j).2.2.1
  have him : (anchor j).im ≠ 0 := by linarith
  unfold principalThree FirstSample.eulerThree
  rw [FirstSample.zeta_eq_rsMain_add_rsTail him 691008]

#print axioms anchor_error
#print axioms anchor_value_error
#print axioms anchor_rs

end FVLT.PhaseAwarePanels.NextPanel.PanelBatch
