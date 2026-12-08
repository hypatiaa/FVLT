import Mathlib.NumberTheory.NumberField.DedekindZeta
import ExtendedRiemannHypothesis
import StatementPins
import CoherentEnergyRHBridge

/-!
# Slot 01: Bi-directional equivalence between `ExtendedRiemannHypothesis.Statement` at `ℚ`
# and the Proof Atlas / FVLT `RiemannHypothesis` endpoints

Strictly copy-only slot experiment (Lean 4.35.0, `-DwarningAsError=true`, `leanchecker`,
zero `sorry`, standard axioms only).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AlpogeSlotExperiment
namespace Slot01

open Filter MeasureTheory NumberField

/-- Specialization of `ExtendedRiemannHypothesis.Statement` to `F = ℚ`. -/
def ERHAtRat : Prop :=
  ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
    (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta ℚ s) ∧
    (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)

theorem erh_implies_erh_at_rat (hERH : ExtendedRiemannHypothesis.Statement) : ERHAtRat :=
  hERH ℚ

private lemma absNorm_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [Infinite R] [IsDedekindDomain S] [Infinite S]
    (e : R ≃+* S) (I : Ideal R) :
    Ideal.absNorm (I.map e.toRingHom) = Ideal.absNorm I := by
  simp only [Ideal.absNorm_apply, Submodule.cardQuot]
  let qEquiv : (R ⧸ I) ≃+* (S ⧸ I.map e.toRingHom) :=
    Ideal.quotientEquiv I (I.map e.toRingHom) e rfl
  exact (Nat.card_congr qEquiv.toEquiv).symm

private lemma card_ideal_absNorm_rat_eq_one {n : ℕ} (_hn : n ≠ 0) :
    Nat.card {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} = 1 := by
  let e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
  let eIdeal : {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} ≃ {J : Ideal ℤ // Ideal.absNorm J = n} :=
    { toFun := fun I => ⟨I.1.map e.toRingHom, (absNorm_map_ringEquiv e I.1).trans I.2⟩
      invFun := fun J => ⟨J.1.map e.symm.toRingHom, (absNorm_map_ringEquiv e.symm J.1).trans J.2⟩
      left_inv := fun I => Subtype.ext <| by simp [Ideal.map_map]
      right_inv := fun J => Subtype.ext <| by simp [Ideal.map_map] }
  rw [Nat.card_congr eIdeal]
  have huniq : Unique {J : Ideal ℤ // Ideal.absNorm J = n} :=
    { default := ⟨Ideal.span {(n : ℤ)}, by simp [Ideal.absNorm_span_singleton]⟩
      uniq := fun J => Subtype.ext <| by
        have hJ := Int.ideal_span_absNorm_eq_self J.1
        rw [J.2] at hJ
        exact hJ.symm }
  exact Nat.card_unique

private lemma dedekindZeta_rat_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta ℚ s = riemannZeta s := by
  rw [NumberField.dedekindZeta, LSeries, zeta_eq_tsum_one_div_nat_cpow hs]
  congr 1
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hs)]
  · simp only [LSeries.term_of_ne_zero hn, card_ideal_absNorm_rat_eq_one hn, Nat.cast_one,
      one_div]

private lemma analyticOn_mul_riemannZeta :
    AnalyticOnNhd ℂ (fun s : ℂ => (s - 1) * riemannZeta s) ({1}ᶜ : Set ℂ) :=
  ((analyticOnNhd_id.sub analyticOnNhd_const).mono (Set.subset_univ _)).mul
    analyticOn_riemannZeta

private lemma convex_upperRightQuadrant : Convex ℝ {w : ℂ | 0 < w.re ∧ 0 < w.im} := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp [hy1, hy2]
  · refine ⟨add_pos_of_pos_of_nonneg (mul_pos ha_pos hx1) (mul_nonneg hb hy1.le),
      add_pos_of_pos_of_nonneg (mul_pos ha_pos hx2) (mul_nonneg hb hy2.le)⟩

private lemma convex_lowerRightQuadrant : Convex ℝ {w : ℂ | 0 < w.re ∧ w.im < 0} := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp [hy1, hy2]
  · refine ⟨add_pos_of_pos_of_nonneg (mul_pos ha_pos hx1) (mul_nonneg hb hy1.le), ?_⟩
    have h1 : a * x.im < 0 := mul_neg_of_pos_of_neg ha_pos hx2
    have h2 : b * y.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hy2.le
    linarith

private lemma convex_strip : Convex ℝ {w : ℂ | 0 < w.re ∧ w.re < 1} := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp [hy1, hy2]
  · refine ⟨add_pos_of_pos_of_nonneg (mul_pos ha_pos hx1) (mul_nonneg hb hy1.le), ?_⟩
    have h1 : a * x.re < a * 1 := mul_lt_mul_of_pos_left hx2 ha_pos
    have h2 : b * y.re ≤ b * 1 := mul_le_mul_of_nonneg_left hy2.le hb
    linarith

private lemma rh_of_erh_at_rat (hERH : ERHAtRat) : _root_.RiemannHypothesis := by
  obtain ⟨Z, hZdiff, hZeq, hZzeros⟩ := hERH
  have hZana : AnalyticOnNhd ℂ Z Set.univ :=
    (differentiableOn_univ.mpr hZdiff).analyticOnNhd isOpen_univ
  have hfg_right : ∀ w : ℂ, 1 < w.re → Z w = (w - 1) * riemannZeta w := by
    intro w hw
    rw [hZeq w hw, dedekindZeta_rat_eq_riemannZeta hw]
  have h_upper_sub : {w : ℂ | 0 < w.re ∧ 0 < w.im} ⊆ ({1}ᶜ : Set ℂ) := by
    intro w hw h1
    rw [Set.mem_singleton_iff] at h1
    subst h1
    norm_num at hw
  have h_lower_sub : {w : ℂ | 0 < w.re ∧ w.im < 0} ⊆ ({1}ᶜ : Set ℂ) := by
    intro w hw h1
    rw [Set.mem_singleton_iff] at h1
    subst h1
    norm_num at hw
  have h_strip_sub : {w : ℂ | 0 < w.re ∧ w.re < 1} ⊆ ({1}ᶜ : Set ℂ) := by
    intro w hw h1
    rw [Set.mem_singleton_iff] at h1
    subst h1
    norm_num at hw
  have h_eq_upper :
      Set.EqOn Z (fun w : ℂ => (w - 1) * riemannZeta w) {w : ℂ | 0 < w.re ∧ 0 < w.im} := by
    apply (hZana.mono (Set.subset_univ _)).eqOn_of_preconnected_of_eventuallyEq
      (analyticOn_mul_riemannZeta.mono h_upper_sub) convex_upperRightQuadrant.isPreconnected
      (show (2 : ℂ) + Complex.I ∈ {w : ℂ | 0 < w.re ∧ 0 < w.im} by norm_num)
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (1 : ℝ) < ((2 : ℂ) + Complex.I).re by norm_num)]
      with w hw
    exact hfg_right w hw
  have h_eq_lower :
      Set.EqOn Z (fun w : ℂ => (w - 1) * riemannZeta w) {w : ℂ | 0 < w.re ∧ w.im < 0} := by
    apply (hZana.mono (Set.subset_univ _)).eqOn_of_preconnected_of_eventuallyEq
      (analyticOn_mul_riemannZeta.mono h_lower_sub) convex_lowerRightQuadrant.isPreconnected
      (show (2 : ℂ) - Complex.I ∈ {w : ℂ | 0 < w.re ∧ w.im < 0} by norm_num)
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (1 : ℝ) < ((2 : ℂ) - Complex.I).re by norm_num)]
      with w hw
    exact hfg_right w hw
  have h_eq_strip :
      Set.EqOn Z (fun w : ℂ => (w - 1) * riemannZeta w) {w : ℂ | 0 < w.re ∧ w.re < 1} := by
    apply (hZana.mono (Set.subset_univ _)).eqOn_of_preconnected_of_eventuallyEq
      (analyticOn_mul_riemannZeta.mono h_strip_sub) convex_strip.isPreconnected
      (show (1 / 2 : ℂ) + Complex.I ∈ {w : ℂ | 0 < w.re ∧ w.re < 1} by norm_num)
    have hopen : IsOpen {w : ℂ | 0 < w.re ∧ 0 < w.im} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_const Complex.continuous_im)
    filter_upwards [hopen.mem_nhds
      (show ((1 / 2 : ℂ) + Complex.I) ∈ {w : ℂ | 0 < w.re ∧ 0 < w.im} by norm_num)] with w hw
    exact h_eq_upper hw
  have h_eq_pos_ne_one : ∀ w : ℂ, 0 < w.re → w ≠ 1 → Z w = (w - 1) * riemannZeta w := by
    intro w hw hw1
    rcases lt_trichotomy w.re 1 with hlt | heq | hgt
    · exact h_eq_strip ⟨hw, hlt⟩
    · rcases ne_or_eq w.im 0 with him | him0
      · rcases lt_or_gt_of_ne him with him_lt | him_gt
        · exact h_eq_lower ⟨hw, him_lt⟩
        · exact h_eq_upper ⟨hw, him_gt⟩
      · exfalso
        exact hw1 (Complex.ext heq him0)
    · exact hfg_right w hgt
  intro s hs htriv hs1
  by_cases hspos : 0 < s.re
  · apply hZzeros s hspos
    rw [h_eq_pos_ne_one s hspos hs1, hs, mul_zero]
  · exfalso
    have hsle : s.re ≤ 0 := not_lt.mp hspos
    by_cases hs0 : s = 0
    · subst hs0
      rw [riemannZeta_zero] at hs
      norm_num at hs
    · have h1s_re : 1 ≤ (1 - s).re := by
        simp only [Complex.sub_re, Complex.one_re]
        linarith
      have h1s_nat : ∀ n : ℕ, 1 - s ≠ -n := by
        intro n hn
        have hre := congrArg Complex.re hn
        simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
        linarith
      have h1s_ne1 : 1 - s ≠ 1 := by
        intro h
        apply hs0
        linear_combination -h
      have hfe := riemannZeta_one_sub h1s_nat h1s_ne1
      rw [sub_sub_cancel, hs] at hfe
      have h2ne : (2 : ℂ) ≠ 0 := by norm_num
      have h2pi_ne : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) ≠ 0 := by
        apply Complex.cpow_ne_zero_iff.mpr
        left
        exact mul_ne_zero h2ne (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have hgamma_ne : Complex.Gamma (1 - s) ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos (by linarith)
      have hzeta1s_ne : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re h1s_re
      have hcos0 : Complex.cos (Real.pi * (1 - s) / 2) = 0 := by
        by_contra hcos
        have hprod : 2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
            Complex.cos (Real.pi * (1 - s) / 2) * riemannZeta (1 - s) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2ne h2pi_ne) hgamma_ne) hcos)
            hzeta1s_ne
        exact hprod hfe.symm
      obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos0
      have h1s_eq : 1 - s = (2 * (k : ℂ) + 1) := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        apply mul_left_cancel₀ hpi
        linear_combination (2 : ℂ) * hk
      have hs_eq : s = -(2 * (k : ℂ)) := by
        linear_combination -h1s_eq
      have hre_k : s.re = -2 * (k : ℝ) := by
        have := congrArg Complex.re hs_eq
        simpa using this
      have hk_pos : 0 < k := by
        by_contra hkle
        have hk0 : k ≤ 0 := not_lt.mp hkle
        rcases eq_or_lt_of_le hk0 with rfl | hk_neg
        · apply hs0
          simpa using hs_eq
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
          linarith
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.le_sub_one_of_lt hk_pos)
      apply htriv
      refine ⟨m, ?_⟩
      have hk_eq : k = (m : ℤ) + 1 := by omega
      rw [hs_eq, hk_eq]
      push_cast
      ring

private lemma erh_at_rat_of_rh (hRH : _root_.RiemannHypothesis) : ERHAtRat := by
  refine ⟨riemannZeta₁, differentiable_riemannZeta₁, ?_, ?_⟩
  · intro s hs
    have hs1 : s ≠ 1 := by
      intro h
      subst h
      norm_num at hs
    rw [dedekindZeta_rat_eq_riemannZeta hs, riemannZeta_eq_inv_sub_mul hs1, ← mul_assoc,
      mul_inv_cancel₀ (sub_ne_zero.mpr hs1), one_mul]
  · intro s hs_pos hz
    by_cases hs1 : s = 1
    · subst hs1
      rw [riemannZeta₁_one] at hz
      norm_num at hz
    · have hzeta0 : riemannZeta s = 0 := by
        rw [riemannZeta_eq_inv_sub_mul hs1, hz, mul_zero]
      have htriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
        rintro ⟨n, rfl⟩
        have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by norm_num
        linarith
      exact hRH s hzeta0 htriv hs1

/-- Bi-directional equivalence between `ExtendedRiemannHypothesis.Statement` specialized
to `ℚ` (`ERHAtRat`) and Mathlib's `_root_.RiemannHypothesis`. -/
theorem erh_at_rat_iff_rh : ERHAtRat ↔ _root_.RiemannHypothesis :=
  ⟨rh_of_erh_at_rat, erh_at_rat_of_rh⟩

theorem erh_at_rat_iff_coherent_energy (B : ℕ) :
    ERHAtRat ↔
      ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ X : ℕ, 1 ≤ X → StatementPins.energy B X ≤ C * (X : ℝ) ^ (1 + δ) :=
  erh_at_rat_iff_rh.trans (StatementPins.pin_rh_iff_energy B)

theorem erh_at_rat_iff_prime_torus_norm {B : ℕ} (hB : 1 ≤ B) :
    ERHAtRat ↔
      ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ X : ℕ, 1 ≤ X →
          ∫ θ, ‖StatementPins.poly B X θ‖ ^ 2 ∂StatementPins.nu ≤ C * (X : ℝ) ^ (1 + δ) :=
  erh_at_rat_iff_rh.trans (StatementPins.pin_rh_iff_norm hB)

theorem erh_at_rat_iff_one_sided_scalar (B : ℕ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ERHAtRat ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ n : ℕ in atTop, -(C * (n : ℝ) ^ (1 / 2 + ε)) ≤ σ * StatementPins.scalar B n :=
  erh_at_rat_iff_rh.trans (StatementPins.pin_rh_iff_one_sided B hσ)

theorem erh_at_rat_iff_mertens :
    ERHAtRat ↔
      ∀ ε : ℝ, 0 < ε →
        (fun x : ℝ => ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius k : ℤ) : ℂ))
          =O[atTop] (fun x : ℝ => x ^ (1 / 2 + ε)) :=
  erh_at_rat_iff_rh.trans StatementPins.pin_rh_iff_mertens

theorem erh_implies_principal_right_nonvanishing
    (hERH : ExtendedRiemannHypothesis.Statement) :
    ∀ s : ℂ, (1 / 2 : ℝ) < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  have hRH := rh_of_erh_at_rat (erh_implies_erh_at_rat hERH)
  intro s hs_half hs1 hzeta0
  have htriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by norm_num
    linarith
  have heq := hRH s hzeta0 htriv hs1
  linarith

#print axioms erh_at_rat_iff_rh
#print axioms erh_at_rat_iff_coherent_energy
#print axioms erh_at_rat_iff_prime_torus_norm
#print axioms erh_at_rat_iff_one_sided_scalar
#print axioms erh_at_rat_iff_mertens
#print axioms erh_implies_principal_right_nonvanishing

end Slot01
end AlpogeSlotExperiment
