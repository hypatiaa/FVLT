import ArcDiscrepancy
import ArcBandwidth

noncomputable section

namespace RosetteSmallPrime.Arc
open Set MeasureTheory Polynomial
open scoped Interval BigOperators

def loud (f : ℝ → ℝ) (T x : ℝ) : ℝ := if T < f x then 1 else 0

theorem mesh_integral (f : ℝ → ℝ) (hf : Continuous f) (T : ℝ)
    (B : Finset ℂ) (roots : ∀ x ∈ Ico (0:ℝ) 1, f x = T → phase x ∈ B)
    (phase_inj : InjOn phase (Ico 0 1)) (Q : ℕ) (hQ : 0<Q) :
    |(∑ j ∈ Finset.range Q, loud f T (j/Q))/Q - ∫ x in (0:ℝ)..1, loud f T x|
      ≤ (B.card : ℝ)/Q := by
  classical
  have qpos : (0:ℝ)<Q := by exact_mod_cast hQ
  let a : ℕ → ℝ := fun j => (j:ℝ)/Q
  have step (j : ℕ) : a (j+1)-a j=1/(Q:ℝ) := by simp [a]; ring
  have mono : StrictMono a := by intro i j hij; exact div_lt_div_of_pos_right (by exact_mod_cast hij) qpos
  have aQ : a Q=1 := by simp [a,qpos.ne']
  have a0 : a 0=0 := by simp [a]
  let bad := fun j => ∃ x ∈ Ico (a j) (a (j+1)), f x = T
  let b := (Finset.range Q).filter bad
  have chooseBad (j : ℕ) (hj : j ∈ b) : ∃ x ∈ Ico (a j) (a (j+1)), f x = T :=
    (Finset.mem_filter.mp hj).2
  let pick (j : ℕ) := if h : j ∈ b then (chooseBad j h).choose else 0
  have spec (j : ℕ) (h : j ∈ b) : pick j ∈ Ico (a j) (a (j+1)) ∧ f (pick j)=T := by
    simpa [pick,h] using (chooseBad j h).choose_spec
  have range1 (j : ℕ) (h : j∈b) : pick j ∈ Ico (0:ℝ) 1 := by
    have hj := Finset.mem_range.mp (Finset.mem_filter.mp h).1
    rw [← a0, ← aQ]
    exact ⟨(mono.monotone (Nat.zero_le j)).trans (spec j h).1.1,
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
  have ae (j : ℕ) : |loud f T (a j)/Q-area j| ≤ if bad j then (1/(Q:ℝ)) else 0 := by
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
      have hconst : (Ioo (a j) (a (j+1))).EqOn (loud f T) (fun _ => loud f T (a j)) := by
        intro x hx
        have nohit : ∀ y ∈ Icc (a j) x, f y ≠ T :=
          fun y hy he => hb ⟨y, ⟨hy.1,hy.2.trans_lt hx.2⟩,he⟩
        by_cases h0 : T < f (a j) <;> by_cases h1 : T < f x
        · simp [loud,h0,h1]
        · obtain ⟨y,hy,he⟩ := intermediate_value_Icc' hx.1.le hf.continuousOn
              (show T ∈ Icc (f x) (f (a j)) from ⟨le_of_not_gt h1,h0.le⟩)
          exact (nohit y hy he).elim
        · obtain ⟨y,hy,he⟩ := intermediate_value_Icc hx.1.le hf.continuousOn
              (show T ∈ Icc (f (a j)) (f x) from ⟨le_of_not_gt h0,h1.le⟩)
          exact (nohit y hy he).elim
        · simp [loud,h0,h1]
      have e := intervalIntegral.integral_congr_Ioo_of_le (μ:=volume) ha hconst
      dsimp [area]
      rw [e,intervalIntegral.integral_const,smul_eq_mul,step]
      simp [div_eq_mul_inv,mul_comm]
  have ar := intervalIntegral.sum_integral_adjacent_intervals (a:=a) (n:=Q)
    (fun j _ => integ (a j) (a (j+1)))
  rw [a0,aQ] at ar
  rw [← ar, Finset.sum_div, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range Q, |loud f T (a j)/Q-area j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range Q, (if bad j then (1/(Q:ℝ)) else 0) := Finset.sum_le_sum (fun j _ => ae j)
    _ = b.card / (Q:ℝ) := by rw [← Finset.sum_filter]; simp [b,div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast bc) qpos.le

theorem phase_unit (x : ℝ) : ‖phase x‖ = 1 := by simp [phase, Complex.norm_exp, Complex.mul_re]

theorem phase_inj_unit : InjOn phase (Ico (0 : ℝ) 1) := by
  intro x hx y hy he
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have him := congrArg Complex.im hn
  simp [Complex.mul_im,Complex.mul_re] at him
  have hxy : x = y + (n:ℝ) := by
    apply mul_left_cancel₀ (show (2*Real.pi:ℝ)≠0 by positivity)
    linarith
  have hlo : (-1:ℝ) < n := by linarith [hx.1, hy.2]
  have hhi : (n:ℝ)<1 := by linarith [hx.2, hy.1]
  have h1 : (-1:ℤ)<n := by exact_mod_cast hlo
  have h2 : n<1 := by exact_mod_cast hhi
  have : n=0 := by omega
  simpa [this] using hxy

noncomputable def circleEnergy (p : ℝ[X]) (x : ℝ) : ℝ :=
  ‖p.eval₂ Complex.ofRealHom (phase x)‖^2

/-- The discrete fair-clock loud fraction differs from its continuous-circle
occupation by at most two ticks per degree, with no regular-value hypothesis. -/
theorem circle_discrepancy (p : ℝ[X]) (T : ℝ) (Q : ℕ) (hQ : 0<Q) :
    |(∑ j ∈ Finset.range Q, loud (circleEnergy p) T (j/Q))/Q -
      ∫ x in (0:ℝ)..1, loud (circleEnergy p) T x| ≤ 2*(p.natDegree : ℝ)/Q := by
  classical
  let aux := levelAux p T
  by_cases ha : aux = 0
  · have he (x : ℝ) : circleEnergy p x = T :=
      (root_levelAux_iff p T _ (phase_unit x)).mp (by change aux.IsRoot _; simp [ha])
    have hz : loud (circleEnergy p) T = fun _ => 0 := by ext x; simp [loud,he x]
    simp [hz]
    positivity
  · have hp : Continuous phase := by unfold phase; fun_prop
    have hf : Continuous (circleEnergy p) :=
      ((p.continuous_eval₂ Complex.ofRealHom).comp hp).norm.pow 2
    apply (mesh_integral _ hf T aux.roots.toFinset (by
      intro x _ hx
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ha).mpr
        ((root_levelAux_iff p T _ (phase_unit x)).mpr hx))) phase_inj_unit Q hQ).trans
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg Q)
    exact_mod_cast (Multiset.toFinset_card_le aux.roots).trans
      ((Polynomial.card_roots' _).trans (degree_levelAux p T))

end RosetteSmallPrime.Arc
