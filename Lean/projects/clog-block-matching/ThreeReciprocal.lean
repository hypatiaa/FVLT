import ThreeRegion
import CrystalBridgeConverseC2
import CrystalBridgeConverseC4
import ReciprocalUniformLogStrip
open Metric Set
noncomputable section
namespace AtlasLog
open RHConnections RHConnections.PerronRamp RHConnections.ZetaDiskLog RHConnections.MertensCriterion
open RHConnections.ZetaAbelGrowth RHConnections.ZetaZeroFreeRegion RHConnections.ReciprocalLocalComparison
open Ratioque.CrystalBridge
theorem three_euler_bound {s : ℂ} (hs : 1 < s.re) :
    ‖invL3 s‖ ≤ 2 + 1/(s.re-1) := by
  let b : ℂ := (s.re:ℂ)
  have hb : 1 < b.re := hs
  have hbs : Summable (LSeries.term (1:ℕ → ℂ) b) := LSeriesSummable_one_iff.mpr hb
  have hms : Summable (LSeries.term (twistedCoeff chi3) s) := by
    rw [twistedCoeff_eq_LSeries_mul]; exact DirichletCharacter.LSeriesSummable_mul chi3 (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  have hterm (n : ℕ) : ‖LSeries.term (twistedCoeff chi3) s n‖ ≤ (LSeries.term (1:ℕ → ℂ) b n).re := by
    by_cases hn : n = 0
    · simp [hn]
    rw [LSeries.norm_term_eq,ite_eq_right hn,LSeries.term_of_ne_zero hn]
    have hcoeff : ‖(twistedCoeff chi3) n‖ ≤ 1 := by
      rw [twistedCoeff,norm_mul]
      apply (mul_le_mul_of_nonneg_right (chi3.norm_le_one _) (norm_nonneg _)).trans
      rw [one_mul,Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n)
    change _ ≤ (1 / (n:ℂ)^(s.re:ℂ)).re
    rw [show (n:ℂ) = ((n:ℝ):ℂ) by simp, ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    exact div_le_div_of_nonneg_right hcoeff (by positivity)
  have hbound : ‖invL3 s‖ ≤ (riemannZeta b).re := by
    rw [invL3,L3,← C4.twisted_lseries_eq_inv chi3 hs, ← LSeries_one_eq_riemannZeta hb, LSeries, LSeries, Complex.re_tsum hbs]
    exact (norm_tsum_le_tsum_norm hms.norm).trans (hms.norm.tsum_le_tsum hterm ((Complex.hasSum_iff _ _).mp hbs.hasSum).1.summable)
  have hb1 : b ≠ 1 := fun he => by simp [he] at hb
  have hp : 0 < s.re := by linarith
  have h : ‖riemannZeta b‖ ≤ ‖b/(b-1)‖ + ‖b‖/b.re := zeta_vertical_bound hp hb1
  have hdiff : b-1 = ((s.re-1:ℝ):ℂ) := by simp [b]
  rw [norm_div,hdiff] at h
  have hbn : ‖b‖ = s.re := by simp [b,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  rw [hbn,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hs),show b.re = s.re from rfl,div_self hp.ne'] at h
  refine (hbound.trans (Complex.re_le_norm _)).trans (h.trans ?_)
  field_simp [(sub_pos.mpr hs)]
  linarith
private theorem disk_three_data {B : ℝ} (growth : ∀ w : ℂ, 1/2 ≤ w.re → w.re ≤ 2 → 1 ≤ |w.im| → ‖L3 w‖ ≤ B*(1+|w.im|)) (_hB : 0<B) {C a t : ℝ} (hC : 0<C) (hCa : C≤1/2) (ha : 0<a) (haC : a≤C)
    (hn : ∀ s : ℂ, 1-C/heightFactor s.im < s.re → L3 s ≠ 0) (ht : max 5 B≤|t|) :
    let H := heightFactor t
    let c : ℂ := ⟨1+a/H,t⟩
    let R := C/(4*H)
    ∀ w ∈ ball c R, L3 w ≠ 0 ∧ w ≠ 1 ∧ ‖L3 w‖ ≤ Real.exp (2*H) := by
  dsimp only
  intro w hw
  have ht5 := (le_max_left (5:ℝ) B).trans ht
  have htB := (le_max_right (5:ℝ) B).trans ht
  let H := heightFactor t
  let c : ℂ := ⟨1+a/H,t⟩
  let R := C/(4*H)
  have hH : 1≤H := heightFactor_one_le _
  have hHp : 0<H := by linarith
  have hR : 0<R := by positivity
  have hRsmall : R≤1/2 := by
    apply (div_le_iff₀ (by positivity : 0<4*H)).mpr
    linarith
  have hA : a/H≤1/2 := (div_le_self ha.le hH).trans (haC.trans hCa)
  have hD : ‖w-c‖ < R := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hw
  have hI : |w.im-t| < R := (Complex.abs_im_le_norm (w-c)).trans_lt hD
  have hX : |w.re-(1+a/H)| < R := (Complex.abs_re_le_norm (w-c)).trans_lt hD
  have hJ : heightFactor w.im ≤ 2*H := height_near (by linarith)
  have hpJ : 0 < heightFactor w.im := zero_lt_one.trans_le (heightFactor_one_le _)
  have hx := (abs_lt.mp hX)
  have hi := (abs_lt.mp hI)
  have hratio : R ≤ C/heightFactor w.im := by
    exact div_le_div_of_nonneg_left hC.le hpJ (by linarith)
  have hwz := hn w (by linarith [div_pos ha hHp])
  have him : |t| ≤ 1+|w.im| := by
    calc
      |t| = |-(w.im-t)+w.im| := by ring_nf
      _ ≤ |-(w.im-t)|+|w.im| := abs_add_le _ _
      _ ≤ _ := by rw [abs_neg]; linarith
  have him' : |w.im| ≤ 1+|t| := by
    calc
      |w.im| = |w.im-t+t| := by ring_nf
      _ ≤ |w.im-t|+|t| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hw1 : w≠1 := by intro he; simp [he] at him; linarith
  refine ⟨hwz,hw1,?_⟩
  have hwp : 1/2 ≤ w.re := by linarith [div_pos ha hHp]
  have bound := growth w hwp (by linarith) (by linarith)
  refine bound.trans ?_
  have he : Real.exp H = Real.exp 1*(3+2*|t|) := by
    dsimp [H,heightFactor]; rw [Real.exp_add,Real.exp_log (by positivity)]
  rw [two_mul,Real.exp_add,he]
  have hh := Real.one_le_exp (by norm_num : (0:ℝ)≤1)
  have hm : 3+2*|t| ≤ Real.exp 1*(3+2*|t|) := by nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0≤3+2*|t| by positivity)]
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
private theorem euler_envelope {a q H : ℝ} (ha : 0<a) (hq : 0<q) (hH : 0<H) :
    2+H/a ≤ Real.exp ((2+1/(a*q))+q*H) := by
  let K := 2+1/(a*q)
  have hk : 2 ≤ K := by dsimp [K]; linarith [show 0 < 1/(a*q) by positivity]
  have he : K ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
  have he' := Real.add_one_le_exp (q*H)
  have hm := mul_le_mul he he' (by positivity : 0≤q*H+1) (Real.exp_nonneg K)
  rw [Real.exp_add]
  refine le_trans ?_ hm
  have hc : (1/(a*q))*(q*H) = H/a := by field_simp
  dsimp [K] at *
  nlinarith [mul_pos hq hH]

/-! Adapt the arithmetic-Fourier moving-disk reciprocal proof. The center uses the absolutely convergent twisted Möbius series; C2 supplies the unconditional character growth bound. -/

private theorem three_high_reciprocal {B : ℝ} (growth : ∀ w : ℂ, 1/2 ≤ w.re → w.re ≤ 2 → 1 ≤ |w.im| → ‖L3 w‖ ≤ B*(1+|w.im|)) (hB : 0<B) {C q a : ℝ} (hC : 0<C) (hCa : C≤1/2)
    (hq : 0<q) (hq1 : q≤1) (haeq : a=C*q/64)
    (hn : ∀ s : ℂ, 1-C/heightFactor s.im < s.re → L3 s ≠ 0)
    {s : ℂ} (ht : max 5 B≤|s.im|) (hs : 1-a/heightFactor s.im ≤ s.re) :
    ‖invL3 s‖ ≤ Real.exp (2*(2+1/(a*q))+4*q*heightFactor s.im) := by
  let H := heightFactor s.im
  let c : ℂ := ⟨1+a/H,s.im⟩
  let R := C/(4*H)
  let K := 2+1/(a*q)
  have hH1 : 1≤H := heightFactor_one_le _
  have hH : 0<H := by linarith
  have ha : 0<a := by rw [haeq]; positivity
  have haC : a≤C := by nlinarith [mul_le_mul_of_nonneg_left hq1 hC.le]
  have haH : 0<a/H := by positivity
  have hK : 0<K := by positivity
  have hR : 0<R := by positivity
  have henv := euler_envelope ha hq hH
  have heuler {w : ℂ} (hw : 1+a/H ≤ w.re) :
      ‖invL3 w‖ ≤ Real.exp (K+q*H) := by
    have h := three_euler_bound (by linarith : 1<w.re)
    have hdiv := one_div_le_one_div_of_le haH (show a/H ≤ w.re-1 by linarith)
    rw [show 1/(a/H) = H/a by field_simp] at hdiv
    exact (h.trans (by linarith : 2+1/(w.re-1)≤2+H/a)).trans henv
  by_cases hright : 1+a/H ≤ s.re
  · exact (heuler hright).trans (Real.exp_le_exp.mpr (by change K+q*H≤2*K+4*q*H; nlinarith [mul_pos hq hH]))
  let r := 1+a/H-s.re
  have hr0 : 0<r := sub_pos.mpr (lt_of_not_ge hright)
  have hrad : r≤2*a/H := by
    change 1-a/H ≤ s.re at hs
    dsimp [r]
    linarith [show 2*a/H=2*(a/H) by ring]
  have hratio : 2*r ≤ q*(R-r) := by
    have h1 : 2*a/H = (q*R)/8 := by dsimp [R]; rw [haeq]; ring
    have h2 := mul_le_mul_of_nonneg_right hq1 hr0.le
    rw [h1] at hrad
    nlinarith
  have hrr : r<R := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.mpr h)]
  have hd := disk_three_data growth hB hC hCa ha haC hn ht
  have hfn : ∀ w ∈ ball c R, L3 w ≠ 0 := fun w hw => (hd w hw).1
  have hfa : AnalyticOnNhd ℂ L3 (ball c R) := fun w _ => three_entire w
  have hsphere : s ∈ sphere c r := by
    rw [mem_sphere,dist_eq_norm]
    have he : s-c = ((s.re-(1+a/H):ℝ):ℂ) := by apply Complex.ext <;> simp [c]
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr (lt_of_not_ge hright))]
    dsimp [r]; ring
  have hcv := heuler (w:=c) (le_refl _)
  have hbc := reciprocal_le_exp_disk hR hrr hsphere hfa hfn
    (fun w hw => (hd w hw).2.2) hcv (show 0<2*H+(K+q*H) by positivity)
  apply hbc.trans (Real.exp_le_exp.mpr ?_)
  have hm := mul_le_mul_of_nonneg_left hratio (show 0≤2*H+(K+q*H) by positivity)
  have hb : 2*(2*H+(K+q*H))*r/(R-r) ≤ q*(2*H+(K+q*H)) := by
    apply (div_le_iff₀ (sub_pos.mpr hrr)).mpr
    nlinarith only [hm]
  change K+q*H+_ ≤ 2*K+4*q*H
  nlinarith [mul_le_mul_of_nonneg_right hq1 hK.le,mul_le_mul_of_nonneg_right hq1 (mul_pos hq hH).le]
theorem three_reciprocal_subpower {ε : ℝ} (hε : 0<ε) :
    ∃ c D : ℝ, 0<c ∧ 0≤D ∧
      AnalyticOnNhd ℂ invL3 {s : ℂ | 1-c/heightFactor s.im ≤ s.re} ∧
      ∀ s : ℂ, 1-c/heightFactor s.im ≤ s.re → s.re ≤ 2 →
        ‖invL3 s‖ ≤ D*(1+|s.im|)^ε := by
  obtain ⟨C,hC,hCa,hn⟩ := three_nonzero_region
  obtain ⟨B₀,hB₀,hgrowth⟩ := LFunction_linear_growth chi3
  let q := min 1 (ε/4)
  let a := C*q/64
  let K := 2+1/(a*q)
  have hq : 0<q := lt_min (by norm_num) (by linarith)
  have hq1 : q≤1 := min_le_left _ _
  have hqε : 4*q≤ε := by linarith [min_le_right (1:ℝ) (ε/4)]
  have ha : 0<a := by positivity
  have haC : a<C := by dsimp [a]; nlinarith [mul_le_mul_of_nonneg_left hq1 hC.le]
  have ha' : a≤1/2 := haC.le.trans hCa
  let S := {s : ℂ | 1-a/heightFactor s.im ≤ s.re}
  have hAnal : AnalyticOnNhd ℂ invL3 S := by
    intro s hs
    apply (three_entire s).inv (hn s ?_)
    change 1-a/heightFactor s.im ≤ s.re at hs
    linarith [div_lt_div_of_pos_right haC (zero_lt_one.trans_le (heightFactor_one_le s.im))]
  have hf : Continuous (fun s : ℂ => heightFactor s.im) := by
    unfold heightFactor
    apply continuous_const.add
    apply Continuous.log (by fun_prop)
    intro x
    positivity
  have hclosed : IsClosed S := isClosed_le (continuous_const.sub
    (continuous_const.div hf (fun s => (zero_lt_one.trans_le (heightFactor_one_le s.im)).ne'))) Complex.continuous_re
  let L := closedBall (0:ℂ) (max 5 B₀+3) ∩ S
  have hL : IsCompact L := (isCompact_closedBall 0 _).inter_right hclosed
  have hcont : ContinuousOn (fun s => ‖invL3 s‖) L :=
    fun s hs => (hAnal s hs.2).continuousAt.norm.continuousWithinAt
  obtain ⟨B,hB⟩ := hL.bddAbove_image hcont
  let A := Real.exp (2*K+4*q*(1+Real.log 3))
  let D := max A B
  have hA : 0<A := Real.exp_pos _
  have hD : 0≤D := hA.le.trans (le_max_left _ _)
  refine ⟨a,D,ha,hD,hAnal,?_⟩
  intro s hs hs2
  have hb : 1 ≤ 1+|s.im| := by linarith [abs_nonneg s.im]
  have hpow : 1≤(1+|s.im|)^ε := Real.one_le_rpow hb hε.le
  by_cases ht : max 5 B₀≤|s.im|
  · have hh := three_high_reciprocal hgrowth hB₀ hC hCa hq hq1 (show a=C*q/64 from rfl) hn ht hs
    have hb' : 0<1+|s.im| := by positivity
    have hH : heightFactor s.im ≤ 1+Real.log 3+Real.log (1+|s.im|) := by
      unfold heightFactor
      have hh := Real.log_le_log (show 0<3+2*|s.im| by positivity)
        (show 3+2*|s.im| ≤ 3*(1+|s.im|) by linarith [abs_nonneg s.im])
      rw [Real.log_mul (by norm_num) hb'.ne'] at hh
      linarith
    have hx : 2*K+4*q*heightFactor s.im ≤ (2*K+4*q*(1+Real.log 3))+
        Real.log (1+|s.im|)*ε := by
      nlinarith [mul_le_mul_of_nonneg_left hH (show 0≤4*q by positivity),
        mul_le_mul_of_nonneg_right hqε (Real.log_nonneg hb)]
    refine hh.trans ((Real.exp_le_exp.mpr hx).trans ?_)
    rw [Real.exp_add,← Real.rpow_def_of_pos hb']
    exact mul_le_mul_of_nonneg_right (le_max_left A B) (by positivity)
  · have hsL : s ∈ L := by
      refine ⟨?_,hs⟩
      rw [mem_closedBall,dist_zero_right]
      refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
      have hu := (div_le_self ha.le (heightFactor_one_le s.im)).trans ha'
      rw [abs_of_nonneg (by linarith : 0 ≤ s.re)]
      linarith [lt_of_not_ge ht]
    exact (hB (Set.mem_image_of_mem _ hsL)).trans ((le_max_right A B).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hD))
end AtlasLog
