import FourCharacter

/-! The fixed character of conductor 4. Specialize the arithmetic-Fourier Dirichlet Hadamard product and retain a selected zero in its logarithmic derivative. -/

noncomputable section
namespace AtlasLog.ConductorFour
open RHConnections RHConnections.DirichletZeroSet RHConnections.SpectralTail
open RHConnections.EntireCanonicalProduct RHConnections.ZetaZeroFreeRegion
open RHConnections.PoleCompensation DirichletCharacter

theorem four_odd : chi4.Odd := by
  change (weight4 (-1) : ℂ) = -1
  exact_mod_cast (show weight4 (-1) = -1 by decide)

/-- Keep the contribution of one specified zero when taking the real part
of the completed Hadamard logarithmic derivative. -/
theorem four_completed_selected_zero :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (s ρ : ℂ), 1 < s.re → 0 < ρ.re → LFunction chi4 ρ = 0 →
    ((s-ρ)⁻¹).re - A ≤ (logDeriv (normalizedCompletedDirichlet chi4) s).re := by
  classical
  let D := dirichletProductData chi4 four_primitive chi4_ne_principal
  obtain ⟨b,hb⟩ := dirichlet_hadamard chi4 four_primitive chi4_ne_principal
  refine ⟨max (-b.re) 0, le_max_right .., ?_⟩
  intro s ρ hs hr hρ
  have strip (r : D.Zero) := ((normalized_completed_zero_iff chi4 four_primitive chi4_ne_principal _).mp r.property).1
  have hdis (r : D.Zero) : s ≠ r.val := by
    intro eqv; rw [eqv] at hs; linarith [(strip r).2]
  have term (r : D.Zero) : 0 ≤ ((s-r.val)⁻¹).re := by
    rw [Complex.inv_re,Complex.sub_re]; exact div_nonneg (by linarith [(strip r).2]) (Complex.normSq_nonneg _)
  have refTerm (r : D.Zero) : 0 ≤ r.val⁻¹.re := by
    rw [Complex.inv_re]; exact div_nonneg (strip r).1.le (Complex.normSq_nonneg _)
  have hr1 : ρ.re < 1 := lt_of_not_ge (fun g => four_nonzero_on_one g hρ)
  let r : D.Zero := ⟨ρ,(normalized_completed_zero_iff chi4 four_primitive chi4_ne_principal ρ).mpr ⟨⟨hr,hr1⟩,hρ⟩⟩
  obtain ⟨ha,hf⟩ := D.zero_finite_order r
  let i : D.RepeatedZero := ⟨r,⟨0,zero_order_positive r.property ha hf⟩⟩
  have series : HasSum (fun j : D.RepeatedZero => ((s-j.1.val)⁻¹).re + j.1.val⁻¹.re) (logDeriv D.product s).re := by
    exact (Complex.hasSum_re (show HasSum _ _ from D.product_logDerivative_limit hdis))
  have selected := series.summable.sum_le_tsum {i} (fun j _ => add_nonneg (term j.1) (refTerm j.1))
  rw [Finset.sum_singleton,series.tsum_eq] at selected
  change ((s-ρ)⁻¹).re + ρ⁻¹.re ≤ _ at selected
  change _ ≤ (logDeriv D.F s).re
  rw [D.logDerivative_of_hadamard hb hdis,Complex.add_re]
  linarith [refTerm r,le_max_left (-b.re) 0]

theorem four_gamma_upper : ∃ C : ℝ, ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
    (logDeriv (gammaFactor chi4) s).re ≤ C + 8*Real.log (4+|s.im|) := by
  let c := logDeriv Complex.Gammaℝ (3/2)
  refine ⟨36+‖c‖,?_⟩
  intro s hs h2
  let z := s+1/2
  have hr : z.re = s.re+1/2 := by norm_num [z,Complex.add_re,Complex.div_re]
  have hi : z.im = s.im := by norm_num [z,Complex.add_im,Complex.div_im]
  have hp : 0 ≤ z.re := by linarith
  have hz := realPlaceRelative_log_bound hp
  have hnorm : ‖z‖+1 ≤ 4+|s.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg hp,hr,hi] at h; linarith
  have eqv := realPlaceRelative_eq_gammaDifference hp (by norm_num : 0 ≤ (1:ℂ).re)
  rw [show z+1/2 = s+1 by dsimp [z]; ring,show (1:ℂ)+1/2=3/2 by ring] at eqv
  have hd : DifferentiableAt ℂ Complex.Gammaℝ (s+1) :=
    (gamma_real_analytic_of_re_pos (by simp; linarith)).differentiableAt
  have hf : gammaFactor chi4 = fun w => Complex.Gammaℝ (w+1) := funext four_odd.gammaFactor_def
  rw [hf,logDeriv_apply,show deriv (fun w : ℂ => Complex.Gammaℝ (w+1)) s =
      deriv Complex.Gammaℝ (s+1) by simpa [Function.comp_def] using (hd.hasDerivAt.comp s ((hasDerivAt_id s).add_const 1)).deriv]
  change (logDeriv Complex.Gammaℝ (s+1)).re ≤ _
  have he := congrArg Complex.re eqv
  rw [Complex.sub_re] at he
  have neg := Complex.re_le_norm (-(realPlaceRelative z 1))
  rw [Complex.neg_re,norm_neg] at neg
  linarith [Complex.re_le_norm c,Real.log_le_log (by positivity) hnorm]

def fourSlope (s : ℂ) := -logDeriv (LFunction chi4) s

theorem four_slope_with_zero :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (s ρ : ℂ), 1 < s.re → s.re ≤ 2 → 0 < ρ.re → LFunction chi4 ρ = 0 →
      (fourSlope s).re + ((s-ρ)⁻¹).re ≤ C+8*Real.log (4+|s.im|) := by
  obtain ⟨A,_,ha⟩ := four_completed_selected_zero
  obtain ⟨B,hb⟩ := four_gamma_upper
  refine ⟨max 1 (A+B),le_max_left ..,?_⟩
  intro s ρ hs h2 hr hz
  have h := ha s ρ hs hr hz
  rw [normalized_dirichlet_logDeriv_euler chi4 four_primitive chi4_ne_principal hs,Complex.add_re] at h
  unfold fourSlope; rw [Complex.neg_re]
  linarith [hb s hs h2,le_max_right (1:ℝ) (A+B)]

end AtlasLog.ConductorFour
