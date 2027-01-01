import RosZero
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
The reciprocal integral of the FVLT fair-clock center.

Adapted from hypatiaa/FVLT, revision a44f7e11e57bb66fe8fa151952627deb72f36047,
Lean/projects/arithmetic-fourier-rh/Verified.lean, lines 3224–3249, 3662–3684,
9933–10040 and 10185–10199. The Euler identity here is unconditional for
Re(s)>1. The analytic extension and RH implication explicitly require
the all-epsilon growth estimate on the actual clock centers.
-/
noncomputable section
namespace RosZero
open MeasureTheory Filter Asymptotics
open scoped Topology

/-- The open estimate, stated on the finite clock means. -/
def CenterGrowth : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
  ∀ X : ℕ, 1 ≤ X → ‖center X‖ ≤ C * (X:ℝ) ^ (1/2+ε)

/-- Abel integral of the step function obtained by taking one complete
fair-clock mean per cutoff. -/
def centerIntegral (s : ℂ) : ℂ :=
  s * ∫ x in Set.Ioi (1:ℝ), center ⌊x⌋₊ * (x:ℂ)^(-(s+1))

def moebiusCoeff (n : ℕ) : ℂ := (ArithmeticFunction.moebius n : ℤ)

/-- Absolute triangle bound. No cancellation is used. -/
theorem trivial_bound (n : ℕ) : ‖center n‖ ≤ (n:ℝ) := by
  rw [center_eq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ Finset.Icc 1 n, (1:ℝ) := by
      refine Finset.sum_le_sum ?_
      intro k _
      have h : |(ArithmeticFunction.moebius k : ℤ)| ≤ 1 :=
        ArithmeticFunction.abs_moebius_le_one
      rw [Complex.norm_intCast]
      exact_mod_cast h
    _ = n := by simp

theorem center_euler {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s * centerIntegral s = 1 := by
  have hn : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, moebiusCoeff k) =O[atTop]
      (fun n : ℕ => (n:ℝ)^(1:ℝ)) := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards with n
    simpa [center_eq, moebiusCoeff] using trivial_bound n
  have hconv : LSeriesSummable moebiusCoeff s := ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have hi := LSeries_eq_mul_integral moebiusCoeff (by norm_num : (0:ℝ)≤1) hs hconv hn
  have hEq : LSeries moebiusCoeff s = centerIntegral s := by
    simp only [centerIntegral, center_eq]
    exact hi
  rw [← hEq, ← LSeries_one_eq_riemannZeta hs]
  exact LSeries_one_mul_Lseries_moebius hs

theorem center_reciprocal {s : ℂ} (hs : 1 < s.re) :
    1 / riemannZeta s = centerIntegral s := by
  rw [div_eq_iff (riemannZeta_ne_zero_of_one_le_re hs.le), mul_comm]
  exact (center_euler hs).symm

private def cutMertens : ℝ → ℂ := (Set.Ioi (1:ℝ)).indicator (fun x => center ⌊x⌋₊)

private theorem cut_local : LocallyIntegrableOn cutMertens (Set.Ioi 0) := by
  have h : LocallyIntegrableOn (fun x : ℝ => center ⌊x⌋₊) (Set.Ici 0) := by
    simp only [center_eq]
    simpa only [one_mul, moebiusCoeff] using (locallyIntegrableOn_mul_sum_Icc (m := 1) moebiusCoeff
      (a := (0:ℝ)) le_rfl (locallyIntegrableOn_const (1:ℂ)))
  intro x hx
  obtain ⟨U,hU,hI⟩ := h.mono_set Set.Ioi_subset_Ici_self x hx
  exact ⟨U,hU,hI.indicator measurableSet_Ioi⟩

private theorem mellin_cut_eq (s : ℂ) : mellin cutMertens (-s) =
    ∫ x in Set.Ioi (1:ℝ), center ⌊x⌋₊ * (x:ℂ)^(-(s+1)) := by
  unfold mellin
  have he (x : ℝ) : (x:ℂ)^(-s-1) • cutMertens x =
      (Set.Ioi (1:ℝ)).indicator (fun x : ℝ => center ⌊x⌋₊ * (x:ℂ)^(-(s+1))) x := by
    by_cases hx : x ∈ Set.Ioi (1:ℝ)
    · simp only [cutMertens, Set.indicator_of_mem hx, smul_eq_mul, show -s-1= -(s+1) by ring, mul_comm]
    · simp [cutMertens,Set.indicator_of_notMem hx]
  simp_rw [he]
  rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (by norm_num))]


private theorem cut_growth (hm : CenterGrowth) {ε : ℝ} (he : 0 < ε) :
    cutMertens =O[atTop] (fun x : ℝ => x^(1/2+ε)) := by
  obtain ⟨C,hC,hM⟩ := hm ε he
  refine isBigO_iff.mpr ⟨C,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have h0 : 0 ≤ x := by linarith
  have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx.le)
  rw [cutMertens, Set.indicator_of_mem (Set.mem_Ioi.mpr hx),
    Real.norm_of_nonneg (Real.rpow_nonneg h0 _)]
  exact (hM ⌊x⌋₊ hn).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le h0) (by linarith)) hC)

theorem centerIntegral_analytic (hm : CenterGrowth) :
    AnalyticOnNhd ℂ centerIntegral {s : ℂ | 1/2 < s.re} := by
  unfold centerIntegral
  simp_rw [← mellin_cut_eq]
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro s hs
  change (1/2 : ℝ) < s.re at hs
  let ε : ℝ := (s.re-1/2)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let b := -s.re-1
  have htop : cutMertens =O[atTop] (fun x : ℝ => x^(-(-(1/2+ε)))) := by
    simpa only [neg_neg] using cut_growth hm hε
  have hbot : cutMertens =O[𝓝[>] (0:ℝ)] (fun x : ℝ => x^(-b)) := by
    refine isBigO_iff.mpr ⟨0,?_⟩
    have hh : ∀ᶠ x in 𝓝[>] (0:ℝ), x < 1 :=
      (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hh] with x hx
    simp [cutMertens, not_lt.mpr hx.le]
  have hd := mellin_differentiableAt_of_isBigO_rpow (s := -s) cut_local htop
    (by change -s.re < -(1/2+ε); dsimp [ε]; linarith) hbot
    (by change -s.re-1 < -s.re; linarith)
  exact (differentiableAt_id.mul (hd.comp s differentiableAt_id.neg)).differentiableWithinAt

def regularizedZeta : ℂ → ℂ :=
  Function.update (fun t : ℂ => (t-1) * riemannZeta t) 1 1

theorem regularizedZeta_one : regularizedZeta 1 = 1 := by
  simp [regularizedZeta]

theorem regularizedZeta_germ {s : ℂ} (hs : s ≠ 1) :
    regularizedZeta =ᶠ[nhds s] fun t => (t-1) * riemannZeta t := by
  filter_upwards [eventually_ne_nhds hs] with t ht
  exact Function.update_of_ne ht ..

theorem regularizedZeta_analytic (s : ℂ) : AnalyticAt ℂ regularizedZeta s := by
  have away : ∀ t : ℂ, t ≠ 1 → AnalyticAt ℂ regularizedZeta t := by
    intro t ht
    exact (((analyticAt_id.sub analyticAt_const).mul
      (analyticOn_riemannZeta t ht)).congr (regularizedZeta_germ ht).symm)
  rcases eq_or_ne s 1 with rfl | hs
  · apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with t ht using (away t ht).differentiableAt
    · simpa only [regularizedZeta, continuousAt_update_same] using riemannZeta_residue_one
  · exact away s hs

theorem extended_product (hm : CenterGrowth) {s : ℂ} (hs : 1/2 < s.re) :
    regularizedZeta s * centerIntegral s = s - 1 := by
  let H : Set ℂ := {s | 1/2 < s.re}
  have hA : AnalyticOnNhd ℂ (regularizedZeta * centerIntegral) H :=
    (fun z hz => (regularizedZeta_analytic z).mul (centerIntegral_analytic hm z hz))
  have hB : AnalyticOnNhd ℂ (fun s : ℂ => s-1) H := fun _ _ => analyticAt_id.sub analyticAt_const
  have h2 : (2:ℂ) ∈ H := by norm_num [H]
  have hb : {s : ℂ | 1 < s.re} ∈ 𝓝 (2:ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have he : regularizedZeta * centerIntegral =ᶠ[𝓝 (2:ℂ)] (fun s : ℂ => s-1) := by
    filter_upwards [hb] with z hz
    have hz1 : z ≠ 1 := by intro h; change 1 < z.re at hz; simp [h] at hz
    change regularizedZeta z * centerIntegral z = z-1
    rw [(regularizedZeta_germ hz1).eq_of_nhds, mul_assoc, center_euler hz, mul_one]
  exact hA.eqOn_of_preconnected_of_eventuallyEq hB (convex_halfSpace_re_gt (1/2)).isPreconnected
    h2 he (show s ∈ H from hs)

theorem centerIntegral_one (hm : CenterGrowth) : centerIntegral 1 = 0 := by
  simpa [regularizedZeta_one] using extended_product hm (s := 1) (by norm_num)

theorem extended_euler (hm : CenterGrowth) {s : ℂ} (hs : 1/2 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s * centerIntegral s = 1 := by
  have h := extended_product hm hs
  rw [(regularizedZeta_germ hs1).eq_of_nhds, mul_assoc] at h
  exact mul_left_cancel₀ (sub_ne_zero.mpr hs1) (h.trans (mul_one _).symm)

theorem right_zero_free_of_center (hm : CenterGrowth) :
    ∀ s : ℂ, 1/2 < s.re → riemannZeta s ≠ 0 := by
  intro s hs
  by_cases hs1 : s = 1
  · subst s; exact riemannZeta_ne_zero_of_one_le_re (by norm_num)
  exact left_ne_zero_of_mul_eq_one (extended_euler hm hs hs1)

theorem riemannHypothesis_of_right_zero_free
    (hfree : ∀ s : ℂ, 1/2 < s.re → riemannZeta s ≠ 0) : RiemannHypothesis := by
  intro s hz htriv hs1
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num [riemannZeta_zero] at hz
  have hg : Complex.Gammaℝ s ≠ 0 := by
    rw [Ne, Complex.Gammaℝ_eq_zero_iff]
    rintro ⟨n,hn⟩
    cases n with
    | zero => exact hs0 (by simpa using hn)
    | succ k =>
      apply htriv
      exact ⟨k, by simpa [Nat.cast_succ, neg_mul] using hn⟩
  have hc : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff] at hz
    exact hz.resolve_right hg
  have hdual : riemannZeta (1-s) = 0 := by
    rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr (Ne.symm hs1)),
      completedRiemannZeta_one_sub, hc, zero_div]
  apply le_antisymm
  · by_contra! h
    exact hfree s h hz
  · by_contra! h
    exact hfree (1-s)
      (by simp only [Complex.sub_re, Complex.one_re]; linarith : 1/2 < (1-s).re) hdual

theorem riemannHypothesis_of_center (hm : CenterGrowth) : RiemannHypothesis :=
  riemannHypothesis_of_right_zero_free (right_zero_free_of_center hm)


end RosZero
#print axioms RosZero.center_reciprocal
#print axioms RosZero.centerIntegral_analytic
#print axioms RosZero.extended_euler
#print axioms RosZero.centerIntegral_one
#print axioms RosZero.riemannHypothesis_of_center
