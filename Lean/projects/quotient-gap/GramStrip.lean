import GramLift
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.MellinTransform
/- The regularization and Mellin continuation below adapt ZetaPoleRemoved.lean and
MertensConverse's precursor in the project's arithmetic-fourier-rh Verified.lean,
at a single exponent and with explicit removal of the two prime restrictions. -/
noncomputable section
namespace GramStrip
open ArithmeticFunction Finset GramLift

def mu (q n : ℕ) : ℝ := if n.Coprime q then (moebius n : ℝ) else 0
def M (q t : ℕ) := ∑ i ∈ Ioc 0 t, mu q i

theorem primeFlip {p q : ℕ} (hp : p.Prime) (hq : p.Coprime q) (i : ℕ) :
    mu q (i*p) = -mu (p*q) i := by
  by_cases h : i.Coprime p
  · have e := isMultiplicative_moebius.map_mul_of_coprime h
    unfold mu
    have hl : (i*p).Coprime q ↔ i.Coprime q :=
      Nat.coprime_mul_iff_left.trans ⟨And.left, fun g => ⟨g,hq⟩⟩
    have hr : i.Coprime (p*q) ↔ i.Coprime q :=
      Nat.coprime_mul_iff_right.trans ⟨And.right, fun g => ⟨h,g⟩⟩
    simp only [hl,hr,e,moebius_apply_prime hp]
    split <;> simp
  · have d : p ∣ i := by
      by_contra hn
      exact h (hp.coprime_iff_not_dvd.mpr hn).symm
    have hs : ¬Squarefree (i*p) := by
      intro hs
      exact hp.not_isUnit (hs p (mul_dvd_mul_right d p))
    simp [mu,Nat.coprime_mul_iff_right,h,moebius_eq_zero_of_not_squarefree hs]

theorem restore {p q : ℕ} (hp : p.Prime) (hq : p.Coprime q) (t : ℕ) :
    M q t = M (p*q) t - M (p*q) (t/p) := by
  have e (i : ℕ) : mu q i = mu (p*q) i - if p ∣ i then mu (p*q) (i/p) else 0 := by
    by_cases hd : p ∣ i
    · have hn : ¬i.Coprime p := fun h => hp.coprime_iff_not_dvd.mp h.symm hd
      have hz : mu (p*q) i = 0 := by simp [mu,Nat.coprime_mul_iff_right,hn]
      simp only [hz,hd,↓reduceIte,zero_sub]
      rw [← primeFlip hp hq,Nat.div_mul_cancel hd]
    · have h := (hp.coprime_iff_not_dvd.mpr hd).symm
      unfold mu
      have hr : i.Coprime (p*q) ↔ i.Coprime q :=
        Nat.coprime_mul_iff_right.trans ⟨And.right, fun g => ⟨h,g⟩⟩
      simp [hr,hd]
  unfold M
  simp_rw [e]
  rw [sum_sub_distrib,← sum_filter]
  congr 1
  symm
  apply sum_bij (fun i _ => i*p)
  · intro i hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos (mem_Ioc.mp hi).1 hp.pos,
      (Nat.le_div_iff_mul_le hp.pos).mp (mem_Ioc.mp hi).2⟩,dvd_mul_left _ _⟩
  · exact fun _ _ _ _ h => Nat.mul_right_cancel hp.pos h
  · intro i hi
    obtain ⟨hi,hd⟩ := mem_filter.mp hi
    have h := mem_Ioc.mp hi
    exact ⟨i/p,mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h.1 hd) hp.pos,
      (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [Nat.div_mul_cancel hd]; exact h.2)⟩,
      Nat.div_mul_cancel hd⟩
  · intro i _
    rw [Nat.mul_div_cancel _ hp.pos]

theorem restoreBound {p q : ℕ} (hp : p.Prime) (hq : p.Coprime q)
    {C r : ℝ} (hc : 0 ≤ C) (hr : 0 ≤ r)
    (hm : ∀ t, |M (p*q) t| ≤ C*(t:ℝ)^r) (t : ℕ) :
    |M q t| ≤ 2*C*(t:ℝ)^r := by
  rw [restore hp hq]
  have h := (hm (t/p)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (Nat.div_le_self t p)) hr) hc)
  exact (abs_sub _ _).trans (by linarith [hm t])

theorem unrestricted {C r : ℝ} (hc : 0 ≤ C) (hr : 0 ≤ r)
    (hf : ∀ t, |F t| ≤ C*(t:ℝ)^r) (t : ℕ) : |M 1 t| ≤ 2*(2*C)*(t:ℝ)^r :=
  restoreBound (p:=3) (by decide) (by decide) (by positivity) hr
    (restoreBound (p:=2) (q:=3) (by decide) (by decide) hc hr hf) t

open MeasureTheory Filter Asymptotics
open scoped Topology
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
def moebiusCoeff (n : ℕ) : ℂ := (ArithmeticFunction.moebius n : ℤ)

def mertens (x : ℝ) : ℂ := ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, moebiusCoeff k


theorem bridge (n : ℕ) : mertens n = (M 1 n : ℂ) := by
  have e : Icc 1 n = Ioc 0 n := by ext i; simp; omega
  simp [mertens,Nat.floor_natCast,e,M,mu,moebiusCoeff]

theorem growth {C r : ℝ} (hc : 0 ≤ C) (hr : 0 ≤ r)
    (hf : ∀ t, |F t| ≤ C*(t:ℝ)^r) :
    mertens =O[atTop] (fun x : ℝ => x^r) := by
  refine isBigO_iff.mpr ⟨2*(2*C),?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  have e : mertens x = mertens (⌊x⌋₊:ℝ) := by simp [mertens]
  rw [e,bridge,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hx r)]
  exact (unrestricted hc hr hf _).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (Nat.floor_le hx) hr) (by positivity))

private def cutMertens : ℝ → ℂ := (Set.Ioi (1:ℝ)).indicator mertens

def mertensReciprocal (s : ℂ) : ℂ := s * mellin cutMertens (-s)

private theorem cut_local : LocallyIntegrableOn cutMertens (Set.Ioi 0) := by
  have h : LocallyIntegrableOn mertens (Set.Ici 0) := by
    unfold mertens
    simpa only [one_mul] using (locallyIntegrableOn_mul_sum_Icc (m := 1) moebiusCoeff
      (a := (0:ℝ)) le_rfl (locallyIntegrableOn_const (1:ℂ)))
  intro x hx
  obtain ⟨U,hU,hI⟩ := h.mono_set Set.Ioi_subset_Ici_self x hx
  exact ⟨U,hU,hI.indicator measurableSet_Ioi⟩


variable {r : ℝ}
private theorem cut_growth (hM : mertens =O[atTop] (fun x : ℝ => x^r)) :
    cutMertens =O[atTop] (fun x : ℝ => x^r) := by
  obtain ⟨C,hC⟩ := isBigO_iff.mp hM
  refine isBigO_iff.mpr ⟨C,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),hC] with x hx hc
  simpa only [cutMertens, Set.indicator_of_mem (Set.mem_Ioi.mpr hx)] using hc

theorem mertensReciprocal_analytic (hm : mertens =O[atTop] (fun x : ℝ => x^r)) :
    AnalyticOnNhd ℂ mertensReciprocal {s : ℂ | r < s.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro s hs
  change (r : ℝ) < s.re at hs
  let b := -s.re-1
  have htop : cutMertens =O[atTop] (fun x : ℝ => x^(-(-(r)))) := by
    simpa only [neg_neg] using cut_growth hm
  have hbot : cutMertens =O[𝓝[>] (0:ℝ)] (fun x : ℝ => x^(-b)) := by
    refine isBigO_iff.mpr ⟨0,?_⟩
    have hh : ∀ᶠ x in 𝓝[>] (0:ℝ), x < 1 :=
      (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hh] with x hx
    simp [cutMertens, not_lt.mpr hx.le]
  have hd := mellin_differentiableAt_of_isBigO_rpow (s := -s) cut_local htop
    (by change -s.re < -(r); linarith) hbot
    (by change -s.re-1 < -s.re; linarith)
  exact (differentiableAt_id.mul (hd.comp s differentiableAt_id.neg)).differentiableWithinAt

private theorem mellin_cut_eq (s : ℂ) : mellin cutMertens (-s) =
    ∫ x in Set.Ioi (1:ℝ), mertens x * (x:ℂ)^(-(s+1)) := by
  unfold mellin
  have he (x : ℝ) : (x:ℂ)^(-s-1) • cutMertens x =
      (Set.Ioi (1:ℝ)).indicator (fun x : ℝ => mertens x * (x:ℂ)^(-(s+1))) x := by
    by_cases hx : x ∈ Set.Ioi (1:ℝ)
    · simp only [cutMertens, Set.indicator_of_mem hx, smul_eq_mul, show -s-1= -(s+1) by ring, mul_comm]
    · simp [cutMertens,Set.indicator_of_notMem hx]
  simp_rw [he]
  rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (by norm_num))]


theorem mertensReciprocal_euler (hm : mertens =O[atTop] (fun x : ℝ => x^r))
    (hr : 0 ≤ r) (hr1 : r < 1) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s * mertensReciprocal s = 1 := by
  have ho := hm.comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hn : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, moebiusCoeff k) =O[atTop]
      (fun n : ℕ => (n:ℝ)^r) := by
    change (fun n : ℕ => mertens (n:ℝ)) =O[atTop] (fun n : ℕ => (n:ℝ)^r) at ho
    simpa only [mertens, Nat.floor_natCast] using ho
  have hconv : LSeriesSummable moebiusCoeff s := ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have hi := LSeries_eq_mul_integral moebiusCoeff hr (hr1.trans hs) hconv hn
  have hEq : LSeries moebiusCoeff s = mertensReciprocal s := by
    rw [mertensReciprocal,mellin_cut_eq]
    exact hi
  rw [← hEq, ← LSeries_one_eq_riemannZeta hs]
  exact LSeries_one_mul_Lseries_moebius hs

theorem right_zero_free_of_mertens (hm : mertens =O[atTop] (fun x : ℝ => x^r)) (hr : 0 ≤ r) (hr1 : r < 1) :
    ∀ s : ℂ, r < s.re → riemannZeta s ≠ 0 := by
  let H : Set ℂ := {s | r < s.re}
  have hA : AnalyticOnNhd ℂ (regularizedZeta * mertensReciprocal) H :=
    (fun z hz => (regularizedZeta_analytic z).mul (mertensReciprocal_analytic hm z hz))
  have hB : AnalyticOnNhd ℂ (fun s : ℂ => s-1) H := fun _ _ => analyticAt_id.sub analyticAt_const
  have h2 : (2:ℂ) ∈ H := by norm_num [H]; linarith
  have hb : {s : ℂ | 1 < s.re} ∈ 𝓝 (2:ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have he : regularizedZeta * mertensReciprocal =ᶠ[𝓝 (2:ℂ)] (fun s : ℂ => s-1) := by
    filter_upwards [hb] with z hz
    have hz1 : z ≠ 1 := by intro h; change 1 < z.re at hz; simp [h] at hz
    change regularizedZeta z * mertensReciprocal z = z-1
    rw [(regularizedZeta_germ hz1).eq_of_nhds, mul_assoc, mertensReciprocal_euler hm hr hr1 hz, mul_one]
  have hall := hA.eqOn_of_preconnected_of_eventuallyEq hB (convex_halfSpace_re_gt (r)).isPreconnected h2 he
  intro s hs
  by_cases hs1 : s = 1
  · subst s; exact riemannZeta_ne_zero_of_one_le_re (by norm_num)
  intro hz
  have h := hall (show s ∈ H from hs)
  change regularizedZeta s * mertensReciprocal s = s-1 at h
  rw [(regularizedZeta_germ hs1).eq_of_nhds,hz,mul_zero,zero_mul] at h
  exact (sub_ne_zero.mpr hs1) h.symm


theorem prefixStrip {C : ℝ} (hc : 0 ≤ C) (hr : 0 ≤ r) (hr1 : r < 1)
    (hf : ∀ t, |F t| ≤ C*(t:ℝ)^r) :
    ∀ s : ℂ, r < s.re → riemannZeta s ≠ 0 :=
  right_zero_free_of_mertens (growth hc hr hf) hr hr1

theorem dyadicStrip {C : ℝ} (hc : 0 ≤ C) (hr : 0 < r) (hr1 : r < 1)
    (h : ∀ m, |F m - F (m/2)| ≤ C*(m:ℝ)^r) :
    ∀ s : ℂ, r < s.re → riemannZeta s ≠ 0 :=
  prefixStrip (div_nonneg hc (sub_nonneg.mpr
    (Real.rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hr).le))
    hr.le hr1 (GramLift.dyadicPrefix hc hr h)
end GramStrip
end
#print axioms GramStrip.primeFlip
#print axioms GramStrip.restore
#print axioms GramStrip.restoreBound
#print axioms GramStrip.unrestricted
#print axioms GramStrip.regularizedZeta_one
#print axioms GramStrip.regularizedZeta_germ
#print axioms GramStrip.regularizedZeta_analytic
#print axioms GramStrip.bridge
#print axioms GramStrip.growth
#print axioms GramStrip.cut_local
#print axioms GramStrip.cut_growth
#print axioms GramStrip.mertensReciprocal_analytic
#print axioms GramStrip.mellin_cut_eq
#print axioms GramStrip.mertensReciprocal_euler
#print axioms GramStrip.right_zero_free_of_mertens
#print axioms GramStrip.prefixStrip
#print axioms GramStrip.dyadicStrip

