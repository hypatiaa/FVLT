import ThreeZeroFree

/-! Compact-height nonvanishing and the high-zero estimate give one logarithmic zero-free region at every height. -/

noncomputable section
namespace AtlasLog
open RHConnections RHConnections.ZetaZeroFreeRegion Set Metric DirichletCharacter

abbrev L3 := LFunction chi3
abbrev invL3 (s : ℂ) := (L3 s)⁻¹

theorem three_entire (s : ℂ) : AnalyticAt ℂ L3 s :=
  (differentiable_LFunction chi3_ne_principal).analyticAt s

theorem three_nonzero_region :
    ∃ C : ℝ, 0 < C ∧ C ≤ 1/2 ∧ ∀ s : ℂ, 1-C/heightFactor s.im < s.re → L3 s ≠ 0 := by
  let K := closedBall (0:ℂ) 3 ∩ L3 ⁻¹' {0}
  have hk : IsCompact K := (isCompact_closedBall 0 _).inter_right
    (isClosed_singleton.preimage (continuous_iff_continuousAt.mpr (fun s => (three_entire s).continuousAt)))
  have compactGap : ∃ d : ℝ, 0<d ∧ ∀ s ∈ K, s.re ≤ 1-d := by
    by_cases ne : K.Nonempty
    · obtain ⟨p,hp,hm⟩ := hk.exists_isMaxOn ne Complex.continuous_re.continuousOn
      have hpr : p.re < 1 := lt_of_not_ge (fun g => three_nonzero_on_one g hp.2)
      exact ⟨1-p.re,by linarith,fun s hs => by simpa using (show s.re ≤ p.re from hm hs)⟩
    · exact ⟨1,by norm_num,fun s hs => (ne ⟨s,hs⟩).elim⟩
  obtain ⟨c,hc,high⟩ := three_high_zero_exclusion
  obtain ⟨d,hd,low⟩ := compactGap
  let C := min (1/2) (min (c/2) d)
  have pos : 0<C := lt_min (by norm_num) (lt_min (by positivity) hd)
  have upper : C≤1/2 := min_le_left .. 
  have cd : C≤d := (min_le_right ..).trans (min_le_right ..)
  have cc : C≤c/2 := (min_le_right ..).trans (min_le_left ..)
  refine ⟨C,pos,upper,?_⟩
  intro s hs hz
  have h1 := heightFactor_one_le s.im
  have hh : 0<heightFactor s.im := lt_of_lt_of_le zero_lt_one h1
  have w := div_le_self pos.le h1
  have sr : 0<s.re := by linarith
  have sr1 : s.re<1 := lt_of_not_ge (fun g => three_nonzero_on_one g hz)
  by_cases ht : 1 ≤ |s.im|
  · let Q := 1+Real.log (4+2*|s.im|)
    have q : 0<Q := by dsimp [Q]; linarith [Real.log_nonneg (show 1≤4+2*|s.im| by linarith [abs_nonneg s.im])]
    have cmp := Real.log_le_log (show 0<4+2*|s.im| by positivity)
      (show 4+2*|s.im| ≤ 2*(3+2*|s.im|) by linarith [abs_nonneg s.im])
    rw [Real.log_mul (by norm_num) (by positivity)] at cmp
    have qh : Q ≤ 2*heightFactor s.im := by
      dsimp [Q,heightFactor]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
        Real.log_nonneg (show 1≤3+2*|s.im| by linarith [abs_nonneg s.im])]
    have ratio : C/heightFactor s.im ≤ c/Q := (div_le_div_iff₀ hh q).mpr
      (by nlinarith [mul_le_mul_of_nonneg_left qh pos.le,mul_le_mul_of_nonneg_right cc hh.le])
    linarith [high s sr hz ht]
  · have mem : s ∈ K := by
      refine ⟨?_,hz⟩
      rw [mem_closedBall,dist_zero_right]
      have := Complex.norm_le_abs_re_add_abs_im s
      rw [abs_of_pos sr] at this; linarith
    linarith [low s mem]

end AtlasLog
