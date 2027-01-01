import RosZero
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
noncomputable section
open Complex Filter Topology
namespace RosZero

def term (n : ℕ) (z : ℂ) := (↑(n+1 : ℕ) : ℂ) ^ (-z)
def pair (k : ℕ) (z : ℂ) := term (2*k) z - term (2*k+1) z
def eta (z : ℂ) := ∑' k, pair k z

theorem pair_bound (k : ℕ) (z : ℂ) {a R : ℝ} (ha : 0 < a)
    (hz : a < z.re) (hr : ‖z‖ < R) :
    ‖pair k z‖ ≤ R * (1 / |(k:ℝ)+1| ^ (1+a)) := by
  let l : ℝ := (2*k+1 : ℕ)
  have hk : (k:ℝ)+1 ≤ l := by unfold l; push_cast; linarith
  have hp : 0 < l := by linarith
  have hn : -z ≠ 0 := neg_ne_zero.mpr (by intro h; simp [h] at hz; linarith)
  have h := (convex_Icc l (l+1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => (x:ℂ)^(-z)) (f' := fun x => -z * (x:ℂ)^(-z-1))
    (C := R * (1 / |(k:ℝ)+1| ^ (1+a)))
    (fun x hx => (hasDerivAt_ofReal_cpow_const (hp.trans_le hx.1).ne' hn).hasDerivWithinAt)
    (by
      intro x hx
      have xp := hp.trans_le hx.1
      rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos xp, sub_re, neg_re, one_re,
        show -z.re - 1 = -(1+z.re) by ring, Real.rpow_neg xp.le, one_div,
        abs_of_pos (by positivity : 0 < (k:ℝ)+1)]
      apply mul_le_mul hr.le _ (by positivity) ((norm_nonneg z).trans hr.le)
      exact inv_anti₀ (by positivity) (le_trans
        (Real.rpow_le_rpow (by positivity) (hk.trans hx.1) (by positivity))
        (Real.rpow_le_rpow_of_exponent_le (by linarith [hx.1]) (by linarith))))
    (Set.right_mem_Icc.mpr (by linarith)) (Set.left_mem_Icc.mpr (by linarith))
  rw [show l-(l+1) = -1 by ring, norm_neg, norm_one, mul_one] at h
  simpa [pair,term,l] using h

theorem eta_diff (z : ℂ) (hz : 0 < z.re) : DifferentiableAt ℂ eta z := by
  let U := {w : ℂ | z.re/2 < w.re} ∩ {w | ‖w‖ < ‖z‖+1}
  have ho : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hm : z ∈ U := ⟨by dsimp; linarith, by dsimp; linarith⟩
  have h := differentiableOn_tsum_of_summable_norm (F := pair)
    (((Real.summable_one_div_nat_add_rpow 1 (1+z.re/2)).mpr (by linarith)).mul_left (‖z‖+1))
    (by
      intro k
      unfold pair term
      apply DifferentiableOn.sub <;> fun_prop (disch := positivity))
    ho (fun k w hw => pair_bound k w (by linarith) hw.1 hw.2)
  exact h.differentiableAt (ho.mem_nhds hm)


theorem eta_right {z : ℂ} (hz : 1 < z.re) :
    eta z = (1 - 2 ^ (1-z)) * riemannZeta z := by
  have hs : Summable (fun n => term n z) := by
    simpa [Function.comp_def, term, cpow_neg, one_div] using
      (Complex.summable_one_div_nat_cpow.mpr hz).comp_injective Nat.succ_injective
  have he := hs.comp_injective (show Function.Injective (fun k : ℕ => 2*k) by intro i j h; dsimp at h; omega)
  have ho := hs.comp_injective (show Function.Injective (fun k : ℕ => 2*k+1) by intro i j h; dsimp at h; omega)
  have htotal : (∑' k, term k z) = riemannZeta z := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz]
    simp [term,cpow_neg,one_div]
  have hodd : (∑' k, term (2*k+1) z) = (2:ℂ)^(-z) * riemannZeta z := by
    rw [← htotal, ← tsum_mul_left]
    apply tsum_congr
    intro k
    unfold term
    rw [show 2*k+1+1=2*(k+1) by omega]
    simpa using mul_cpow_ofReal_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (by positivity : (0:ℝ) ≤ ↑(k+1:ℕ)) (-z)
  have ht := tsum_even_add_odd (f := fun n => term n z) he ho
  rw [htotal, hodd] at ht
  unfold eta pair
  dsimp only [Function.comp_def] at he ho
  rw [he.tsum_sub ho, hodd, sub_eq_add_neg (1:ℂ) z, cpow_add _ _ (by norm_num : (2:ℂ) ≠ 0), cpow_one]
  linear_combination ht

theorem eta_strip {z : ℂ} (hz : 0 < z.re) (hu : z.re < 1) :
    eta z = (1 - 2 ^ (1-z)) * riemannZeta z := by
  let w : ℂ := 2 + (if 0 ≤ z.im then I else -I)
  have hw : w.re = 2 := by unfold w; split <;> simp
  let U : Set ℂ := {s | 0 < s.re ∧ s ≠ 1}
  have ho : IsOpen U := (isOpen_lt continuous_const continuous_re).inter (isClosed_singleton (x := (1:ℂ))).isOpen_compl
  have hf : AnalyticOnNhd ℂ eta U :=
    DifferentiableOn.analyticOnNhd (fun x hx => (eta_diff x hx.1).differentiableWithinAt) ho
  have hg : AnalyticOnNhd ℂ (fun s => (1 - 2 ^ (1-s)) * riemannZeta s) U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.mul _ (differentiableAt_riemannZeta hx.2)
    fun_prop (disch := norm_num)
  have hs : segment ℝ z w ⊆ U := by
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    constructor
    · simp only [add_re, smul_re, smul_eq_mul, hw]
      nlinarith
    · intro h
      have hi := congrArg Complex.im h
      have hr := congrArg Complex.re h
      simp only [add_re, smul_re, smul_eq_mul, hw, one_re] at hr
      have hb' : 0 < b := by nlinarith
      unfold w at hi
      split at hi <;> simp at hi <;> nlinarith
  apply (hf.mono hs).eqOn_of_preconnected_of_eventuallyEq (hg.mono hs)
    (convex_segment z w).isPreconnected (right_mem_segment ℝ z w) _ (left_mem_segment ℝ z w)
  filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds (by linarith : 1 < w.re))]
    with s hs' using eta_right hs'

theorem paired_zero {z : ℂ} (hz : 0 < z.re) (hu : z.re < 1) :
    riemannZeta z = 0 ↔ eta z = 0 := by
  have h : 1 - (2:ℂ)^(1-z) ≠ 0 := by
    intro he
    have hn := congrArg norm (sub_eq_zero.mp he)
    have heq := norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 2) (1-z)
    norm_num at heq
    rw [norm_one, heq] at hn
    exact (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) (sub_pos.mpr hu)).ne hn
  rw [eta_strip hz hu, mul_eq_zero, or_iff_right h]

theorem clock_zero (b : ArithmeticFunction ℂ) (hb : jumps * b = 1)
    {z : ℂ} (hz : 0 < z.re) (hu : z.re < 1) :
    riemannZeta z = 0 ↔
      (∑' k : ℕ, (b (2*k+1) * arrow z (2*k+1) - b (2*k+2) * arrow z (2*k+2))) = 0 := by
  rw [paired_zero hz hu]
  have e (n : ℕ) : b (n+1) * arrow z (n+1) = term n z := by
    rw [from_clock b hb z (by omega), term, cpow_neg, one_div]
  have h : eta z = ∑' k : ℕ, (b (2*k+1) * arrow z (2*k+1) - b (2*k+2) * arrow z (2*k+2)) := by
    apply tsum_congr
    intro k
    exact congrArg₂ (· - ·) (e (2*k)).symm (e (2*k+1)).symm
  rw [h]
end RosZero

namespace RosZero
theorem paired_summable {z : ℂ} (hz : 0 < z.re) :
    Summable (fun k => pair k z) := by
  apply Summable.of_norm_bounded
    (((Real.summable_one_div_nat_add_rpow 1 (1+z.re/2)).mpr (by linarith)).mul_left (‖z‖+1))
  intro k
  exact pair_bound k z (by linarith) (by linarith) (by linarith)
end RosZero
#print axioms RosZero.center_eq
#print axioms RosZero.jump
#print axioms RosZero.inverse
#print axioms RosZero.reconstruct
#print axioms RosZero.arrow_eq
#print axioms RosZero.from_clock
#print axioms RosZero.paired_summable
#print axioms RosZero.eta_strip
#print axioms RosZero.clock_zero
namespace RosZero
open Finset
theorem prime_log {n : ℕ} (hn : 0 < n) :
    Real.log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
  have h : (∏ p ∈ n.primeFactors, (p:ℝ) ^ n.factorization p) = n := by
    have he := Nat.prod_factorization_pow_eq_self hn.ne'
    rw [Finsupp.prod, Nat.support_factorization] at he
    exact_mod_cast he
  conv_lhs => rw [← h]
  rw [Real.log_prod (by
    intro p hp
    have := (Nat.mem_primeFactors.mp hp).1.pos
    positivity)]
  simp [Real.log_pow]

theorem prime_arrow (z : ℂ) {n : ℕ} (hn : 0 < n) :
    arrow z n = ((n:ℝ) ^ (-z.re) : ℝ) *
      pen z.im (-(∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p) / Real.pi) := by
  rw [← prime_log hn]
  rfl

def white (r : ℕ → ℂ) (m : ℕ) := (∑ j ∈ range m, r (j+1)) / m

theorem white_step (r : ℕ → ℂ) (m : ℕ) (hm : 0 < m) :
    white r (m+1) - white r m = (r (m+1) - white r m) / ((m:ℂ)+1) := by
  unfold white
  rw [sum_range_succ, Nat.cast_succ]
  have h : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h' : (m:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  field_simp
  ring
end RosZero
#print axioms RosZero.prime_arrow
#print axioms RosZero.white_step
