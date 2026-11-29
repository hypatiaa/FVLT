import ArcClock

noncomputable section
namespace RosetteSmallPrime.Arc
open Set MeasureTheory Polynomial Filter
open scoped Interval BigOperators Topology

private theorem mesh_integral_choice (f : ℝ → ℝ) (hf : Continuous f) (T : ℝ)
    (B : Finset ℂ) (roots : ∀ x ∈ Ico (0:ℝ) 1, f x = T → phase x ∈ B)
    (phase_inj : InjOn phase (Ico 0 1)) (Q : ℕ) (hQ : 0<Q)
    (sample : ℕ → ℝ) (hsamp : ∀ j : ℕ, sample j ∈ Icc ((j:ℝ)/Q) (((j+1:ℕ):ℝ)/Q))
    (avoid : ∀ j≤Q, f ((j:ℝ)/Q) ≠ T) :
    |(∑ j ∈ Finset.range Q, loud f T (sample j))/Q - ∫ x in (0:ℝ)..1, loud f T x|
      ≤ (B.card : ℝ)/Q := by
  classical
  have qpos : (0:ℝ)<Q := by exact_mod_cast hQ
  let a : ℕ → ℝ := fun j => (j:ℝ)/Q
  have step (j : ℕ) : a (j+1)-a j=1/(Q:ℝ) := by simp [a]; ring
  have mono : StrictMono a := by intro i j hij; exact div_lt_div_of_pos_right (by exact_mod_cast hij) qpos
  have aQ : a Q=1 := by simp [a,qpos.ne']
  have a0 : a 0=0 := by simp [a]
  let bad := fun j => ∃ x ∈ Ioo (a j) (a (j+1)), f x = T
  let b := (Finset.range Q).filter bad
  have chooseBad (j : ℕ) (hj : j ∈ b) : ∃ x ∈ Ioo (a j) (a (j+1)), f x = T :=
    (Finset.mem_filter.mp hj).2
  let pick (j : ℕ) := if h : j ∈ b then (chooseBad j h).choose else 0
  have spec (j : ℕ) (h : j ∈ b) : pick j ∈ Ioo (a j) (a (j+1)) ∧ f (pick j)=T := by
    simpa [pick,h] using (chooseBad j h).choose_spec
  have range1 (j : ℕ) (h : j∈b) : pick j ∈ Ico (0:ℝ) 1 := by
    have hj := Finset.mem_range.mp (Finset.mem_filter.mp h).1
    rw [← a0, ← aQ]
    exact ⟨(mono.monotone (Nat.zero_le j)).trans (spec j h).1.1.le,
      (spec j h).1.2.trans_le (mono.monotone hj)⟩
  have bc : b.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn (fun j => phase (pick j))
    · intro j hj; exact roots _ (range1 j hj) (spec j hj).2
    · intro i hi j hj h
      have eq := phase_inj (range1 i hi) (range1 j hj) h
      obtain ⟨il,ir⟩ := (spec i hi).1
      obtain ⟨jl,jr⟩ := (spec j hj).1
      rcases lt_trichotomy i j with ht|ht|ht
      · have := mono.monotone ht; linarith
      · exact ht
      · have := mono.monotone ht; linarith
  have fm : Measurable (loud f T) :=
    Measurable.ite (isOpen_lt continuous_const hf).measurableSet measurable_const measurable_const
  have integ (u v : ℝ) : IntervalIntegrable (loud f T) volume u v := by
    apply (intervalIntegrable_const (c := (1:ℝ))).mono_fun' fm.aestronglyMeasurable
    filter_upwards with x
    simp only [loud]
    split <;> norm_num
  let area := fun j => ∫ x in a j..a (j+1), loud f T x
  have ae (j : ℕ) (hj : j < Q) : |loud f T (sample j)/Q-area j| ≤ if bad j then (1/(Q:ℝ)) else 0 := by
    have ha := (mono (Nat.lt_succ_self j)).le
    by_cases hb : bad j
    · simp only [hb, ↓reduceIte]
      have lo : 0≤area j := intervalIntegral.integral_nonneg ha (by intro x _; unfold loud; split <;> norm_num)
      have hi := intervalIntegral.integral_mono_on (μ:=volume) ha (integ _ _) (intervalIntegrable_const (c:=(1:ℝ)))
        (show ∀ x ∈ Icc (a j) (a (j+1)), loud f T x ≤ 1 by intro x _; unfold loud; split <;> norm_num)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, step] at hi
      change area j ≤ _ at hi
      simp only [loud,abs_le]
      split <;> (try simp only [zero_div]) <;> constructor <;> linarith [one_div_pos.mpr qpos]
    · simp only [hb, ↓reduceIte]
      have nohit (y : ℝ) (hy : y ∈ Icc (a j) (a (j+1))) : f y ≠ T := by
        rcases hy.1.eq_or_lt with h|h
        · exact h ▸ avoid j hj.le
        rcases hy.2.eq_or_lt with e|e
        · exact e.symm ▸ avoid (j+1) hj
        exact fun he => hb ⟨y,⟨h,e⟩,he⟩
      have same (x : ℝ) (hx : x ∈ Icc (a j) (a (j+1))) : loud f T x = loud f T (a j) := by
        by_cases h0 : T < f (a j) <;> by_cases h1 : T < f x
        · simp [loud,h0,h1]
        · obtain ⟨y,hy,he⟩ := intermediate_value_Icc' hx.1 hf.continuousOn
              (show T ∈ Icc (f x) (f (a j)) from ⟨le_of_not_gt h1,h0.le⟩)
          exact (nohit y ⟨hy.1,hy.2.trans hx.2⟩ he).elim
        · obtain ⟨y,hy,he⟩ := intermediate_value_Icc hx.1 hf.continuousOn
              (show T ∈ Icc (f (a j)) (f x) from ⟨le_of_not_gt h0,h1.le⟩)
          exact (nohit y ⟨hy.1,hy.2.trans hx.2⟩ he).elim
        · simp [loud,h0,h1]
      have hconst : (Ioo (a j) (a (j+1))).EqOn (loud f T) (fun _ => loud f T (sample j)) := by
        intro x hx
        exact (same x ⟨hx.1.le,hx.2.le⟩).trans (same (sample j) (hsamp j)).symm
      have e := intervalIntegral.integral_congr_Ioo_of_le (μ:=volume) ha hconst
      dsimp [area]
      rw [e,intervalIntegral.integral_const,smul_eq_mul,step]
      simp [div_eq_mul_inv,mul_comm]
  have ar := intervalIntegral.sum_integral_adjacent_intervals (a:=a) (n:=Q)
    (fun j _ => integ (a j) (a (j+1)))
  rw [a0,aQ] at ar
  rw [← ar, Finset.sum_div, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range Q, |loud f T (sample j)/Q-area j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range Q, (if bad j then (1/(Q:ℝ)) else 0) := Finset.sum_le_sum (fun j hj => ae j (Finset.mem_range.mp hj))
    _ = b.card / (Q:ℝ) := by rw [← Finset.sum_filter]; simp [b,div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast bc) qpos.le

private theorem double_sample (g : ℕ → ℝ) (Q : ℕ) (wrap : g Q = g 0) :
    ∑ j ∈ Finset.range (2*Q), g ((j+1)/2) = 2 * ∑ k ∈ Finset.range Q, g k := by
  have contract (n : ℕ) :
      (∑ j ∈ Finset.range (2*n), g ((j+1)/2)) + g 0 =
        2 * (∑ k ∈ Finset.range n, g k) + g n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
      rw [show (2*n+1)/2=n by omega, show (2*n+1+1)/2=n+1 by omega]
      linarith
  linarith [contract Q]

private theorem centered_regular (p : ℝ[X]) (T : ℝ) (Q : ℕ) (hQ : 0<Q)
    (avoid : ∀ j : ℕ, j≤2*Q → circleEnergy p (j/(2*Q)) ≠ T) :
    |(∑ j ∈ Finset.range Q, loud (circleEnergy p) T (j/Q))/Q -
      ∫ x in (0:ℝ)..1, loud (circleEnergy p) T x| ≤ (p.natDegree : ℝ)/Q := by
  classical
  have qpos : (0:ℝ)<Q := by exact_mod_cast hQ
  let f := circleEnergy p
  have hf : Continuous f := ((p.continuous_eval₂ Complex.ofRealHom).comp
    (show Continuous phase by unfold phase; fun_prop)).norm.pow 2
  have hp1 : phase 1 = phase 0 := by
    simp [phase,Complex.exp_two_pi_mul_I]
  let g (k : ℕ) := loud f T ((k:ℝ)/Q)
  have hg : g Q = g 0 := by simp [g, qpos.ne', loud, f, circleEnergy,hp1]
  let sam (j : ℕ) := (((j+1)/2:ℕ):ℝ)/(Q:ℝ)
  have hs (j : ℕ) : sam j ∈ Icc ((j:ℝ)/(2*Q)) (((j+1:ℕ):ℝ)/(2*Q)) := by
    have lo : j ≤ 2*((j+1)/2) := by omega
    have hi : 2*((j+1)/2) ≤ j+1 := by omega
    have eq : sam j = ((2*((j+1)/2):ℕ):ℝ)/(2*Q) := by
      simp [sam]; ring
    rw [eq]
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast lo) (by positivity),
      div_le_div_of_nonneg_right (by exact_mod_cast hi) (by positivity)⟩
  let aux := levelAux p T
  have ha : aux ≠ 0 := by
    intro h
    apply avoid 0 (Nat.zero_le _)
    exact (root_levelAux_iff p T _ (phase_unit _)).mp (by change aux.IsRoot _; simp [h])
  have h := mesh_integral_choice f hf T aux.roots.toFinset (by
    intro x _ hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ha).mpr
      ((root_levelAux_iff p T _ (phase_unit x)).mpr hx))) phase_inj_unit
    (2*Q) (by omega) sam (by simpa using hs) (by simpa using avoid)
  change |(∑ j ∈ Finset.range (2*Q), g ((j+1)/2)) / _ - _| ≤ _ at h
  rw [double_sample g Q hg,Nat.cast_mul,Nat.cast_ofNat,mul_div_mul_left _ _ (by norm_num)] at h
  have cb : aux.roots.toFinset.card ≤ 2*p.natDegree :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (degree_levelAux ..))
  apply h.trans
  calc
    _ ≤ ((2*p.natDegree:ℕ):ℝ)/(2*Q) := div_le_div_of_nonneg_right (by exact_mod_cast cb) (by positivity)
    _ = _ := by push_cast; ring

/-- Sharp clock-to-circle discrepancy. The upper level is strict even when a
mesh sample or a tangency lies exactly on the threshold. -/
theorem circle_discrepancy_sharp (p : ℝ[X]) (T : ℝ) (Q : ℕ) (hQ : 0<Q) :
    |(∑ j ∈ Finset.range Q, loud (circleEnergy p) T (j/Q))/Q -
      ∫ x in (0:ℝ)..1, loud (circleEnergy p) T x| ≤ (p.natDegree : ℝ)/Q := by
  classical
  let f := circleEnergy p
  let S := (Finset.range (2*Q+1)).image (fun j : ℕ => f ((j:ℝ)/(2*Q)))
  have pick (n : ℕ) : ∃ s ∈ Ioo T (T+1/((n:ℝ)+1)), s ∉ S :=
    (Set.Ioo_infinite (by linarith [show (0:ℝ)<1/((n:ℝ)+1) by positivity])).exists_notMem_finset S
  choose s hs avoid using pick
  have hc : Tendsto s atTop (𝓝 T) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n : ℕ => T+1/((n:ℝ)+1)) atTop (𝓝 T) by
        simpa using (tendsto_const_nhds (x:=T)).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)))
    · exact fun n => (hs n).1.le
    · exact fun n => (hs n).2.le
  have point (x : ℝ) : Tendsto (fun n => loud f (s n) x) atTop (𝓝 (loud f T x)) := by
    apply tendsto_const_nhds.congr'
    by_cases ht : T < f x
    · filter_upwards [hc.eventually_lt_const ht] with n hn
      simp [loud,ht,hn]
    · filter_upwards with n
      simp [loud,ht,not_lt.mpr ((le_of_not_gt ht).trans (hs n).1.le)]
  have sumlim : Tendsto (fun n => ∑ j ∈ Finset.range Q, loud f (s n) (j/Q)) atTop
      (𝓝 (∑ j ∈ Finset.range Q, loud f T (j/Q))) := by
    exact tendsto_finsetSum _ (fun j _ => point _)
  have hf : Continuous f := ((p.continuous_eval₂ Complex.ofRealHom).comp
    (show Continuous phase by unfold phase; fun_prop)).norm.pow 2
  have intlim : Tendsto (fun n => ∫ x in (0:ℝ)..1, loud f (s n) x) atTop
      (𝓝 (∫ x in (0:ℝ)..1, loud f T x)) := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    let μ := volume.restrict (Ioc (0:ℝ) 1)
    have : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1)))
    apply tendsto_integral_of_dominated_convergence (μ:=μ) (fun _ => (1:ℝ))
    · intro n
      have hm : Measurable (loud f (s n)) := Measurable.ite
        (isOpen_lt continuous_const hf).measurableSet measurable_const measurable_const
      exact hm.aestronglyMeasurable
    · exact integrable_const _
    · intro n; filter_upwards with x; unfold loud; split <;> norm_num
    · exact ae_of_all μ point
  apply le_of_tendsto ((sumlim.div_const (Q:ℝ)).sub intlim).abs
  filter_upwards with n
  apply centered_regular p (s n) Q hQ
  intro j hj he
  exact avoid n (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),he⟩)

theorem reverse_energy (p : ℝ[X]) : circleEnergy p.reverse = circleEnergy p := by
  funext x
  let z := phase x
  have hu : ‖z‖=1 := phase_unit x
  have hz : z≠0 := by intro h; simp [h] at hu
  have hm := Complex.mul_conj z
  rw [Complex.normSq_eq_norm_sq,hu] at hm
  have hc : (starRingEnd ℂ) z = z⁻¹ := by
    apply mul_left_cancel₀ hz
    simpa [hz] using hm
  have hom : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by ext; simp
  have he := p.hom_eval₂ Complex.ofRealHom (starRingEnd ℂ) z
  rw [hom,hc] at he
  let _ : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have hr := congrArg norm (eval₂_reverse_mul_pow Complex.ofRealHom z⁻¹ p)
  simp only [invOf_eq_inv, inv_inv, norm_mul, norm_pow, norm_inv,hu,inv_one,one_pow,mul_one,
    ← he,Complex.norm_conj] at hr
  exact congrArg (fun y : ℝ => y^2) hr

/-- Width is the occupied high degree minus the occupied low degree.
Mathlib assigns both degrees zero for the zero polynomial. -/
theorem circle_discrepancy_width (p : ℝ[X]) (T : ℝ) (Q : ℕ) (hQ : 0<Q) :
    |(∑ j ∈ Finset.range Q, loud (circleEnergy p) T (j/Q))/Q -
      ∫ x in (0:ℝ)..1, loud (circleEnergy p) T x| ≤
        ((p.natDegree - p.natTrailingDegree : ℕ):ℝ)/Q := by
  simpa only [reverse_energy, Polynomial.reverse_natDegree] using
    circle_discrepancy_sharp p.reverse T Q hQ

open RosetteSmallPrime.ClockFourth

theorem fair_clock_discrepancy_width (X : ℕ) (T : ℝ) :
    |(∑ j ∈ Finset.range (period X), (if T <
      ‖clock (support X) (frequency X) (mertensCoefficient X) j‖^2 then (1:ℝ) else 0)) /
      (period X) - ∫ x in (0:ℝ)..1, loud (circleEnergy (clockPolynomial X)) T x| ≤
        (((clockPolynomial X).natDegree - (clockPolynomial X).natTrailingDegree : ℕ):ℝ) /
        period X := by
  simpa only [loud, circleEnergy, clock_at_tick] using
    circle_discrepancy_width (clockPolynomial X) T (period X) (NeZero.pos _)

theorem fair_clock_width_decay (X : ℕ) (hX : 0<X) :
    (((clockPolynomial X).natDegree - (clockPolynomial X).natTrailingDegree : ℕ):ℝ) /
      period X ≤ 2*(X:ℝ)^(-(2/3:ℝ))+(Nat.log 2 X:ℝ)*(X:ℝ)^(-(3/4:ℝ)) := by
  classical
  have hn : (support X).Nonempty := ⟨1,Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl,hX⟩,by simp⟩⟩
  obtain ⟨d,hd,htop⟩ := Finset.exists_mem_eq_sup (support X) hn (index X)
  have hh := Finset.mem_filter.mp hd
  obtain ⟨hd0,hdX⟩ := Finset.mem_Icc.mp hh.1
  have hs (p : ℕ) (hp : p ∈ d.primeFactorsList) : p^2≤X := by
    simpa [pow_two] using (Finset.mem_filter.mp (hh.2 (by simpa using hp))).2.2
  have hdeg : (clockPolynomial X).natDegree ≤ (support X).sup (index X) :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j hj =>
      (Polynomial.natDegree_C_mul_X_pow_le ..).trans (Finset.le_sup hj))
  rw [htop,←exponent_eq_index hd] at hdeg
  have hh := (Nat.sub_le (clockPolynomial X).natDegree (clockPolynomial X).natTrailingDegree).trans hdeg
  rw [←clockSize_eq]
  have hreal : (((clockPolynomial X).natDegree - (clockPolynomial X).natTrailingDegree : ℕ):ℝ)
      ≤ (exponent X d : ℝ) := by exact_mod_cast hh
  apply (div_le_div_of_nonneg_right hreal (Nat.cast_nonneg (clockSize X))).trans
  rw [exponent_div_clock X d hdX hs]
  exact freq_le X d hX hd0 hdX hs

end RosetteSmallPrime.Arc
