import TailPower
open MeasureTheory Set Filter FourierTransform Real
open scoped SchwartzMap TemperedDistribution ContDiff
noncomputable section
namespace Moving

theorem agree (f : ℝ → ℂ) (i : Integrable f) (m : MemLp f 2) (c : Continuous (𝓕 f)) :
    (fun x => (𝓕 (m.toLp f) : Lp (α := ℝ) ℂ 2 volume) x) =ᵐ[volume] 𝓕 f := by
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num)) c.locallyIntegrable
  intro g gs gc
  have h₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := gc.comp_left rfl
  have h₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let φ := h₁.toSchwartzMap h₂
  have e : ∫ x, 𝓕 φ x • f x = ∫ x, φ x • 𝓕 f x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      continuous_fourierChar continuous_inner φ.integrable i
  calc
    _ = Lp.toTemperedDistribution (𝓕 (m.toLp f)) φ := by simp [φ]
    _ = Lp.toTemperedDistribution (m.toLp f) (𝓕 φ) := by
      rw [← Lp.fourier_toTemperedDistribution_eq]
      rfl
    _ = ∫ x, 𝓕 φ x • f x := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [m.coeFn_toLp] with x h
      rw [h]
    _ = _ := by rw [e]; simp [φ]

theorem plancherel (f : ℝ → ℂ) (i : Integrable f) (m : MemLp f 2) (c : Continuous (𝓕 f)) :
    (∫ x, ‖f x‖^2) = ∫ t, ‖𝓕 f t‖^2 := by
  have e := Lp.inner_fourier_eq (m.toLp f) (m.toLp f)
  rw [L2.inner_def,L2.inner_def] at e
  simp only [inner_self_eq_norm_sq_to_K] at e
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  calc
    _ = ∫ x, ((‖m.toLp f x‖^2 : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [m.coeFn_toLp] with x h
      rw [h]
    _ = _ := by
      simp only [Complex.ofReal_pow]
      refine e.symm.trans ?_
      apply integral_congr_ae
      filter_upwards [agree f i m c] with x h
      rw [h]
      rfl

def atom (k : ℕ) (b : ℝ) : ℝ → ℂ :=
  (Ici (log k)).indicator fun u => (b:ℂ)*↑(exp (-u))
def prim (P : Finset ℕ) (a : ℕ → ℝ) (u : ℝ) := ∑ k ∈ P, atom k (a k) u
def spec (P : Finset ℕ) (a : ℕ → ℝ) := LogMean.series P (fun k => a k / k)
def den (t : ℝ) := 1+(t:ℂ)*Complex.I

theorem atomInt (k : ℕ) (b : ℝ) : Integrable (atom k b) := by
  rw [atom,integrable_indicator_iff measurableSet_Ici,integrableOn_Ici_iff_integrableOn_Ioi]
  have z := integrableOn_exp_mul_complex_Ioi (by norm_num : (-1:ℂ).re < 0) (log k)
  simpa [Complex.ofReal_exp,IntegrableOn] using (Integrable.const_mul z (b:ℂ))

theorem atomBound (k : ℕ) (b u : ℝ) : ‖atom k b u‖ ≤ |b| := by
  unfold atom
  by_cases e : u ∈ Ici (log k)
  · rw [indicator_of_mem e,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    have l : 0 ≤ log k := by
      by_cases z : k = 0
      · simp [z]
      exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z)
    exact mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr (l.trans e)))
  · simp [e]

theorem primitive (P : Finset ℕ) (a : ℕ → ℝ) :
    Integrable (prim P a) ∧ MemLp (prim P a) 2 ∧ Measurable (prim P a) ∧
    ∀ u, ‖prim P a u‖ ≤ ∑ k ∈ P, |a k| := by
  have i : Integrable (prim P a) := integrable_finsetSum _ (fun k _ => atomInt k (a k))
  have b (u : ℝ) : ‖prim P a u‖ ≤ ∑ k ∈ P, |a k| :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => atomBound k (a k) u)
  refine ⟨i,(memLp_two_iff_integrable_sq_norm i.aestronglyMeasurable).mpr ?_,?_,b⟩
  · apply (i.norm.const_mul (∑ k ∈ P, |a k|)).mono_nonneg
    · exact (i.norm.aestronglyMeasurable.pow 2)
    · exact Eventually.of_forall fun _ => sq_nonneg _
    · exact Eventually.of_forall fun u => by rw [sq]; exact mul_le_mul_of_nonneg_right (b u) (norm_nonneg _)
  · unfold prim atom
    fun_prop (disch := exact measurableSet_Ici)

theorem atomFT (k : ℕ) (b : ℝ) (p : 0 < k) (w : ℝ) :
    𝓕 (atom k b) w = ((↑(b/k : ℝ):ℂ)*LogMean.tone k (2*π*w))/den (2*π*w) := by
  let t := 2*π*w
  have pk : (0:ℝ) < k := by exact_mod_cast p
  rw [Real.fourier_real_eq_integral_exp_smul]
  have e : (fun u : ℝ => Complex.exp (↑(-2*π*u*w)*Complex.I) • atom k b u) =
      (Ici (log k)).indicator (fun u => (b:ℂ)*Complex.exp (-den t * ↑u)) := by
    funext u
    by_cases h : u ∈ Ici (log k)
    · simp only [atom,indicator_of_mem h,smul_eq_mul,Complex.ofReal_exp]
      rw [mul_left_comm,← Complex.exp_add]
      unfold den t
      push_cast
      ring_nf
    · simp [atom,h]
  rw [e,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,integral_const_mul,
    integral_exp_mul_complex_Ioi (by simp [den])]
  have z : Complex.exp (-den t * ↑(log k)) = (↑k:ℂ)⁻¹ * LogMean.tone k t := by
    rw [show -den t * ↑(log k) = -↑(log k) + ↑(-t*log k)*Complex.I by unfold den; push_cast; ring,
      Complex.exp_add,Complex.exp_neg,← Complex.ofReal_exp,exp_log pk]
    simp [LogMean.tone]
  rw [z]
  change _ = ((↑(b/k : ℝ):ℂ)*LogMean.tone k t)/den t
  push_cast
  simp only [div_eq_mul_inv,inv_neg]
  ring

def wave (w u : ℝ) := Complex.exp (↑(-2*π*u*w)*Complex.I)
theorem waveInt (f : ℝ → ℂ) (i : Integrable f) (w : ℝ) :
    Integrable (fun u => wave w u * f u) := by
  apply i.norm.mono' ((show Continuous (wave w) by unfold wave; fun_prop).aestronglyMeasurable.mul i.aestronglyMeasurable)
  exact Eventually.of_forall fun u => by
    change ‖wave w u * f u‖ ≤ ‖f u‖
    rw [norm_mul,wave,Complex.norm_exp_ofReal_mul_I,one_mul]

theorem transform (P : Finset ℕ) (a : ℕ → ℝ) (p : ∀ k ∈ P, 0 < k) (w : ℝ) :
    𝓕 (prim P a) w = spec P a (2*π*w)/den (2*π*w) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ u, wave w u * ∑ k ∈ P, atom k (a k) u) = _
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum P (fun k _ => waveInt _ (atomInt k (a k)) w)]
  unfold spec LogMean.series
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← atomFT k (a k) (p k hk),Real.fourier_real_eq_integral_exp_smul]
  rfl

def diff (f : ℝ → ℂ) (s u : ℝ) := f (u+s)-f u

theorem translated (f : ℝ → ℂ) (i : Integrable f) (s w : ℝ) :
    𝓕 (diff f s) w = TailPower.shift s (2*π*w)*𝓕 f w := by
  rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul]
  change (∫ u, wave w u * (f (u+s)-f u)) = _*(∫ u, wave w u*f u)
  simp_rw [mul_sub]
  rw [integral_sub (waveInt _ (i.comp_add_right s) w) (waveInt _ i w),TailPower.shift,sub_mul,one_mul]
  congr 1
  conv => rhs; rw [← integral_add_right_eq_self (fun u => wave w u*f u) s,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  unfold wave
  rw [← mul_assoc,← Complex.exp_add]
  push_cast
  ring_nf

theorem normDen (t : ℝ) : ‖den t‖^2 = 1+t^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [den,sq]

theorem specCont (P : Finset ℕ) (a : ℕ → ℝ) : Continuous (spec P a) := by
  unfold spec LogMean.series LogMean.tone
  fun_prop

theorem ftCont (P : Finset ℕ) (a : ℕ → ℝ) (p : ∀ k ∈ P, 0 < k) :
    Continuous (𝓕 (prim P a)) := by
  have h : ∀ t, den t ≠ 0 := by
    intro t ht
    have := normDen t
    rw [ht,norm_zero] at this
    nlinarith
  simp_rw [show 𝓕 (prim P a) = fun w => spec P a (2*π*w)/den (2*π*w) from funext (transform P a p)]
  apply Continuous.div ((specCont P a).comp (by fun_prop : Continuous (fun w : ℝ => 2*π*w)))
  · unfold den; fun_prop
  · exact fun _ => h _

def E (f : ℝ → ℂ) (s u : ℝ) := ‖diff f s u‖^2

theorem fixed (P : Finset ℕ) (a : ℕ → ℝ) (p : ∀ k ∈ P, 0 < k)
    (Y s : ℝ) (y : 1 ≤ Y) (h : |s| ≤ 1/Y)
    (i : Integrable (TailPower.density Y (spec P a))) :
    Y^2*(∫ u, E (prim P a) s u) + (∫ u, ‖prim P a u‖^2) ≤
      5*(∫ t, TailPower.density Y (spec P a) t)/(2*π) := by
  let f := prim P a
  obtain ⟨fi,fm,_,_⟩ := primitive P a
  have fc := ftCont P a p
  have di : Integrable (diff f s) := (fi.comp_add_right s).sub fi
  have dm : MemLp (diff f s) 2 := (fm.comp_measurePreserving (measurePreserving_add_right volume s)).sub fm
  have dc : Continuous (𝓕 (diff f s)) := by
    rw [show 𝓕 (diff f s) = fun w => TailPower.shift s (2*π*w)*𝓕 f w from funext (translated f fi s)]
    exact Continuous.mul (by unfold TailPower.shift; fun_prop) fc
  have ft (g : ℝ → ℂ) (gi : Integrable g) (gm : MemLp g 2) (gc : Continuous (𝓕 g)) :
      Integrable (fun t => ‖𝓕 g t‖^2) := by
    apply (memLp_two_iff_integrable_sq_norm gc.aestronglyMeasurable).mp
    exact (Lp.memLp (𝓕 (gm.toLp g) : Lp (α := ℝ) ℂ 2 volume)).ae_eq (agree g gi gm gc)
  unfold E
  rw [plancherel _ di dm dc,plancherel _ fi fm fc,← integral_const_mul,
    ← integral_add ((ft _ di dm dc).const_mul (Y^2)) (ft f fi fm fc)]
  have eq (w : ℝ) :
      Y^2*‖𝓕 (diff f s) w‖^2 + ‖𝓕 f w‖^2 = TailPower.shifted Y s (spec P a) (2*π*w) := by
    rw [translated f fi,show 𝓕 f w = _ from transform P a p w,norm_mul,norm_div,mul_pow,div_pow,normDen]
    unfold TailPower.shifted
    ring
  simp_rw [eq]
  rw [Measure.integral_comp_mul_left,smul_eq_mul,abs_of_pos (by positivity),← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (TailPower.shiftIntegral Y s y h _ (specCont P a) i).2 (by positivity)

structure Nice (f : ℝ → ℂ) : Prop where
  meas : Measurable f
  bd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C
  lp : MemLp f 2

theorem good (P : Finset ℕ) (a : ℕ → ℝ) : Nice (prim P a) := by
  obtain ⟨_,l,m,b⟩ := primitive P a
  exact ⟨m,⟨_,b⟩,l⟩

theorem finiteInt {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (f : ℝ → ℂ) (n : Nice f) (u v : α → ℝ) (hu : Measurable u) (hv : Measurable v) :
    Integrable (fun x => ‖f (u x)-f (v x)‖^2) μ := by
  obtain ⟨C,b⟩ := n.bd
  apply Integrable.of_bound (((n.meas.comp hu).sub (n.meas.comp hv)).norm.pow_const 2).aestronglyMeasurable
    ((C+C)^2)
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (b _) (b _))) 2

theorem logBudget (g : ℝ → ℝ) (ig : Integrable g) (nn : ∀ u, 0 ≤ g u)
    (a b : ℝ) (p : 0 < a) (ab : a ≤ b) :
    (∫ x in Icc a b, g (log x)) ≤ b*(∫ u, g u) := by
  have im : exp '' Icc (log a) (log b) = Icc a b := by
    ext x
    constructor
    · rintro ⟨u,⟨l,r⟩,rfl⟩
      exact ⟨(log_le_iff_le_exp p).mp l,(le_log_iff_exp_le (p.trans_le ab)).mp r⟩
    · rintro ⟨l,r⟩
      have px := p.trans_le l
      exact ⟨log x,⟨log_le_log p l,log_le_log px r⟩,exp_log px⟩
  have e := integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Icc (a := log a) (b := log b))
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn (fun x => g (log x))
  rw [im] at e
  simp only [abs_of_pos (exp_pos _),smul_eq_mul,log_exp] at e
  rw [e,← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := Icc (log a) (log b)) (ig.const_mul b)
    (Eventually.of_forall fun x => mul_nonneg (p.le.trans ab) (nn x)))
  apply integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg (exp_pos x).le (nn x))
    (ig.const_mul b).integrableOn
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact mul_le_mul_of_nonneg_right ((le_log_iff_exp_le (p.trans_le ab)).mp hx.2) (nn _)

theorem slide (g : ℝ → ℝ) (a b d : ℝ) (h : a ≤ b) :
    (∫ x in Icc a b, g (x+d)) = ∫ x in Icc (a+d) (b+d), g x := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_comp_add_right,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (add_le_add_left h d)]

theorem square (a b : ℂ) : ‖a-b‖^2 ≤ 2*(‖a‖^2+‖b‖^2) := by
  have e := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

theorem area (a b C : ℝ) (h : a ≤ b) : (∫ _x in Icc a b, C) = (b-a)*C := by
  rw [setIntegral_const,volume_real_Icc_of_le h,smul_eq_mul]

def avg (f : ℝ → ℂ) (a b x : ℝ) := ∫ s in Icc a b, E f s (log x)

theorem link (f : ℝ → ℂ) (n : Nice f) (x H h : ℝ) (hp : 0 < h)
    (l : 0 ≤ log (x+H)-log x) (r : log (x+H)-log x ≤ h) :
    h * ‖f (log (x+H))-f (log x)‖^2 ≤ 2*(avg f 0 h x + avg f (-h) h (x+H)) := by
  let u := log x
  let v := log (x+H)
  let g := fun r => E f r v
  have i (a b z : ℝ) : IntegrableOn (fun s => E f s z) (Icc a b) :=
    finiteInt f n (fun s => z+s) (fun _ => z) (by fun_prop) measurable_const
  have j : IntegrableOn (fun s => g (s+(u-v))) (Icc 0 h) :=
    finiteInt f n (fun s => v+(s+(u-v))) (fun _ => v) (by fun_prop) measurable_const
  have z : (∫ s in Icc 0 h, g (s+(u-v))) ≤ avg f (-h) h (x+H) := by
    rw [slide g _ _ _ hp.le]
    apply setIntegral_mono_set (i (-h) h v) (Eventually.of_forall fun _ => sq_nonneg _)
    exact Eventually.of_forall (Icc_subset_Icc (by unfold u v; linarith) (by unfold u v; linarith))
  change h*‖f v-f u‖^2 ≤ _
  calc
    _ = ∫ _s in Icc 0 h, ‖f v-f u‖^2 := by rw [area _ _ _ hp.le,sub_zero]
    _ ≤ ∫ s in Icc 0 h, 2*(E f s u + g (s+(u-v))) := by
      apply integral_mono (integrable_const _) (((i 0 h u).add j).const_mul 2)
      intro s
      have k := square (f (u+s)-f u) (f (u+s)-f v)
      rw [show f (u+s)-f u-(f (u+s)-f v) = f v - f u by abel] at k
      unfold g E diff
      simp only [Pi.add_apply]
      rw [show v+(s+(u-v)) = u+s by ring]
      exact k
    _ ≤ _ := by
      rw [integral_const_mul,integral_add (i 0 h u) j]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl z) (by norm_num)

theorem boxInt (f : ℝ → ℂ) (n : Nice f) (a b c d : ℝ) :
    Integrable (Function.uncurry (fun x s => E f s (log x)))
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) :=
  finiteInt f n (fun p : ℝ × ℝ => log p.1+p.2) (fun p => log p.1) (by fun_prop) (by fun_prop)

theorem boxBound (f : ℝ → ℂ) (n : Nice f) (a b c d K : ℝ)
    (p : 0 < a) (ab : a ≤ b) (cd : c ≤ d)
    (h : ∀ s ∈ Icc c d, (∫ u, E f s u) ≤ K) :
    (∫ x in Icc a b, avg f c d x) ≤ (d-c)*(b*K) := by
  have i := boxInt f n a b c d
  unfold avg
  rw [integral_integral_swap i,← area _ _ _ cd]
  apply setIntegral_mono_on i.integral_prod_right (integrable_const _) measurableSet_Icc
  intro s hs
  have j : MemLp (diff f s) 2 :=
    (n.lp.comp_measurePreserving (measurePreserving_add_right volume s)).sub n.lp
  exact (logBudget (E f s) ((memLp_two_iff_integrable_sq_norm j.aestronglyMeasurable).mp j)
    (fun _ => sq_nonneg _) a b p ab).trans (mul_le_mul_of_nonneg_left (h s hs) (p.le.trans ab))

def jump (f : ℝ → ℂ) (H x : ℝ) := ‖f (log (x+H))-f (log x)‖^2

theorem variableShift (f : ℝ → ℂ) (n : Nice f) (X H K : ℝ) (p : 0 < H)
    (u : H ≤ X) (k : 0 ≤ K)
    (fixedCost : ∀ s, |s| ≤ H/X → (∫ z, E f s z) ≤ K) :
    (∫ x in Icc X (2*X), jump f H x) ≤ 16*X*K := by
  have xp := p.trans_le u
  let h := H/X
  have hp : 0 < h := div_pos p xp
  have e : X ≤ 2*X := by linarith
  have i : IntegrableOn (avg f 0 h) (Icc X (2*X)) := (boxInt f n X (2*X) 0 h).integral_prod_left
  have j : IntegrableOn (fun x => avg f (-h) h (x+H)) (Icc X (2*X)) := by
    have z : Integrable (Function.uncurry (fun x s => E f s (log (x+H))))
        ((volume.restrict (Icc X (2*X))).prod (volume.restrict (Icc (-h) h))) :=
      finiteInt f n (fun q : ℝ × ℝ => log (q.1+H)+q.2) (fun q => log (q.1+H)) (by fun_prop) (by fun_prop)
    exact z.integral_prod_left
  have b := boxBound f n X (2*X) 0 h K xp e hp.le
    (fun s hs => fixedCost s (abs_le.mpr ⟨by linarith [hs.1],hs.2⟩))
  have c := boxBound f n (X+H) (2*X+H) (-h) h K (by positivity) (by linarith)
    (by linarith) (fun s hs => fixedCost s (abs_le.mpr hs))
  apply le_of_mul_le_mul_left _ hp
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ x in Icc X (2*X), 2*(avg f 0 h x + avg f (-h) h (x+H)) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg hp.le (sq_nonneg _))
        ((i.add j).const_mul 2)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      obtain ⟨l,r,_⟩ := TailPower.logShift X H x xp p hx.1
      exact link f n x H h hp l r
    _ ≤ _ := by
      rw [integral_const_mul,integral_add i j,slide (avg f (-h) h) X (2*X) H e]
      linarith [mul_nonneg (sub_nonneg.mpr u) (mul_nonneg hp.le k)]

def G (P : Finset ℕ) (a : ℕ → ℝ) (x : ℝ) := ∑ k ∈ P, if (k:ℝ) ≤ x then a k else 0

theorem atLog (P : Finset ℕ) (a : ℕ → ℝ) (p : ∀ k ∈ P, 0 < k) (x : ℝ) (xp : 0 < x) :
    prim P a (log x) = ↑(G P a x / x) := by
  unfold G prim
  rw [Finset.sum_div,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have l : log x ∈ Ici (log k) ↔ (k:ℝ) ≤ x := log_le_log_iff (by exact_mod_cast p k hk) xp
  by_cases h : (k:ℝ) ≤ x
  · rw [atom,indicator_of_mem (l.mpr h),ite_eq_left h,exp_neg,exp_log xp,div_eq_mul_inv,Complex.ofReal_mul]
  · simp [atom,mt l.mp h,h]

def window (P : Finset ℕ) (a : ℕ → ℝ) (H x : ℝ) :=
  (∑ k ∈ P, if x < (k:ℝ) ∧ (k:ℝ) ≤ x+H then a k else 0)/H

theorem halfOpen (P : Finset ℕ) (a : ℕ → ℝ) (H x : ℝ) (h : 0 < H) :
    window P a H x = (G P a (x+H)-G P a x)/H := by
  unfold window G
  rw [← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> grind

theorem localCost (P : Finset ℕ) (a : ℕ → ℝ) (p : ∀ k ∈ P, 0 < k)
    (X H x : ℝ) (hp : 0 < H) (u : H ≤ X) (hx : x ∈ Icc X (2*X)) :
    window P a H x ^2 ≤ 18*(X/H)^2*jump (prim P a) H x + 2*‖prim P a (log x)‖^2 := by
  have xp := hp.trans_le (u.trans hx.1)
  rw [halfOpen P a H x hp,TailPower.endpoints _ _ _ xp hp,jump,atLog P a p _ (by positivity),
    atLog P a p _ xp,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  have l : (x+H)/H ≤ 3*(X/H) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [hx.2]) hp.le
  have z := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) l 2)
    (sq_nonneg (G P a (x+H)/(x+H)-G P a x/x))
  nlinarith only [z,sq_nonneg ((x+H)/H*(G P a (x+H)/(x+H)-G P a x/x)-G P a x/x)]

theorem assemble (P : Finset ℕ) (a : ℕ → ℝ) (p : ∀ k ∈ P, 0 < k)
    (X H K : ℝ) (hp : 0 < H) (u : H ≤ X) (k : 0 ≤ K)
    (cost : ∀ s, |s| ≤ H/X → (X/H)^2*(∫ z, E (prim P a) s z) +
      (∫ z, ‖prim P a z‖^2) ≤ K) :
    (∫ x in Icc X (2*X), window P a H x ^2) / X ≤ 292*K := by
  have xp := hp.trans_le u
  let f := prim P a
  have n : Nice f := good P a
  have y : 0 < (X/H)^2 := by positivity
  have b : (∫ z, ‖f z‖^2) ≤ K := by
    have g := cost 0 (by rw [abs_zero]; positivity)
    exact le_trans (le_add_of_nonneg_left (mul_nonneg y.le (integral_nonneg fun _ => sq_nonneg _))) g
  have e := variableShift f n X H (K/(X/H)^2) hp u (by positivity) (by
    intro s hs
    rw [le_div_iff₀ y,mul_comm]
    exact le_trans (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)) (cost s hs))
  have j : IntegrableOn (jump f H) (Icc X (2*X)) :=
    finiteInt f n (fun x => log (x+H)) (fun x => log x) (by fun_prop) (by fun_prop)
  have l : IntegrableOn (fun x => ‖f (log x)‖^2) (Icc X (2*X)) := by
    obtain ⟨C,z⟩ := n.bd
    apply Integrable.of_bound ((n.meas.comp measurable_log).norm.pow_const 2).aestronglyMeasurable (C^2)
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (z _) 2
  have d := logBudget (fun z => ‖f z‖^2) ((memLp_two_iff_integrable_sq_norm
    n.lp.aestronglyMeasurable).mp n.lp) (fun _ => sq_nonneg _) X (2*X) xp (by linarith)
  rw [div_le_iff₀ xp]
  calc
    _ ≤ ∫ x in Icc X (2*X), 18*(X/H)^2*jump f H x + 2*‖f (log x)‖^2 := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        ((j.const_mul _).add (l.const_mul _))
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact localCost P a p X H x hp u hx
    _ ≤ _ := by
      rw [integral_add (j.const_mul _) (l.const_mul _),integral_const_mul,integral_const_mul]
      have g := mul_le_mul_of_nonneg_left e y.le
      rw [show (X/H)^2*(16*X*(K/(X/H)^2)) = 16*X*K by field_simp] at g
      linarith only [g,d,mul_le_mul_of_nonneg_left b xp.le]

theorem transfer (P : Finset ℕ) (a : ℕ → ℝ) (p : ∀ k ∈ P, 0 < k)
    (X H : ℝ) (hp : 0 < H) (u : H ≤ X)
    (i : Integrable (TailPower.density (X/H) (spec P a))) :
    (∫ x in Icc X (2*X), window P a H x ^2) / X ≤
      292*(5*(∫ t, TailPower.density (X/H) (spec P a) t)/(2*π)) := by
  have xp := hp.trans_le u
  apply assemble P a p X H _ hp u
  · have e : 0 ≤ ∫ t, TailPower.density (X/H) (spec P a) t :=
      integral_nonneg fun _ => by unfold TailPower.density TailPower.wt; positivity
    positivity
  intro s hs
  exact fixed P a p _ s ((one_le_div hp).mpr u) (by rw [one_div,inv_div]; exact hs) i

theorem winInt (P : Finset ℕ) (a : ℕ → ℝ) (H X : ℝ) :
    IntegrableOn (fun x => window P a H x ^2) (Icc X (2*X)) := by
  have z : Measurable (window P a H) := by
    unfold window
    apply Measurable.div_const
    apply Finset.measurable_fun_sum
    intro k _
    exact Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add_const H))) measurable_const measurable_const
  apply Integrable.of_bound (z.pow_const 2).aestronglyMeasurable (((∑ k ∈ P, |a k|)/|H|)^2)
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs,window,abs_div]
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  exact Finset.sum_le_sum fun k _ => by split <;> simp

theorem specInt (P : Finset ℕ) (a : ℕ → ℝ) (Y : ℝ) (p : 0 < Y) :
    Integrable (TailPower.density Y (spec P a)) := by
  let C := ∑ k ∈ P, |a k / (k:ℝ)|
  have b (t : ℝ) : ‖spec P a t‖ ≤ C := by
    unfold spec LogMean.series
    apply le_trans (norm_sum_le _ _)
    apply Finset.sum_le_sum
    intro k _
    rw [norm_mul,LogMean.tone,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  apply (TailPower.total Y (2*Y*C^2) p (by positivity) _ (specCont P a) _).1
  intro j
  have e : -TailPower.rad Y j ≤ TailPower.rad Y j := by
    unfold TailPower.rad
    exact neg_le_self (by positivity)
  unfold TailPower.mass TailPower.ball FreqGate.power
  apply le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (integrable_const (C^2)) (Eventually.of_forall fun t => pow_le_pow_left₀ (norm_nonneg _) (b t) 2))
  rw [area _ _ _ e]
  unfold TailPower.rad
  exact le_of_eq (by ring)

theorem movingWindow (P : Finset ℕ) (a : ℕ → ℝ) (p : ∀ k ∈ P, 0 < k)
    (X H : ℝ) (hp : 0 < H) (u : H ≤ X) :
    (∫ x in Icc X (2*X), window P a H x ^2) / X ≤
      292*(5*(∫ t, TailPower.density (X/H) (spec P a) t)/(2*π)) := by
  exact transfer P a p X H hp u (specInt P a _ (div_pos (hp.trans_le u) hp))

theorem adjacent (P : Finset ℕ) (a : ℕ → ℝ) (x H K : ℝ) (h : 0 < H) (k : 0 < K) :
    H*window P a H x + K*window P a K (x+H) = (H+K)*window P a (H+K) x := by
  rw [halfOpen _ _ _ _ h,halfOpen _ _ _ _ k,halfOpen _ _ _ _ (add_pos h k),add_assoc x H K]
  field_simp
  ring

def sites (a b c d : ℕ) := ((Finset.Ioc a b) ×ˢ (Finset.Ioc c d)).image TypeTwo.prod
def weights (sw odd : Bool) (U a b l r c d v w : ℕ) :=
  LogMean.group (Finset.Ioc a b) (Finset.Ioc c d) (LogMean.num sw odd U l r)
    (LogMean.num (!sw) odd U v w)

theorem sitesPos (a b c d : ℕ) (k : ℕ) (hk : k ∈ sites a b c d) : 0 < k := by
  obtain ⟨⟨i,j⟩,h,rfl⟩ := Finset.mem_image.mp hk
  simp only [Finset.mem_product,Finset.mem_Ioc] at h
  exact Nat.mul_pos (by omega : 0 < i) (by omega : 0 < j)

theorem grouped (sw odd : Bool) (U a b l r c d v w : ℕ) :
    (fun t => FreqGate.first sw odd U a b l r t * FreqGate.first (!sw) odd U c d v w t) =
    spec (sites a b c d) (weights sw odd U a b l r c d v w) := by
  rw [LogMean.identify,LogMean.identify,LogMean.multiply _ _ _ _
    (fun i hi => by have := Finset.mem_Ioc.mp hi; omega)
    (fun j hj => by have := Finset.mem_Ioc.mp hj; omega)]
  unfold spec sites
  congr 1
  funext k
  unfold weights LogMean.group
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p hp
  rw [LogMean.coef,LogMean.coef,div_mul_div_comm,← Nat.cast_mul,(Finset.mem_filter.mp hp).2]

theorem product (sw odd : Bool) (U a b l r c d v w : ℕ) (n L R M X H : ℝ)
    (hl : 2 ≤ L) (hr : L^3 ≤ R)
    (hx : H ≤ X) (m : 1 ≤ M) (x : M ≤ X)
    (left : ∀ k ∈ Finset.Ioc a b, M ≤ k ∧ (k:ℝ) ≤ 2*M)
    (right : ∀ k ∈ Finset.Ioc c d, X/M ≤ 3*k ∧ (k:ℝ) ≤ 3*(X/M))
    (xx : X ≤ 2*n) (h : R^9 ≤ H) (base : Real.sqrt n ≤ 64*H*L^24)
    (scaleM : M ≤ Real.sqrt X)
    (N J : ℕ) (F V : ℝ) (hv : 0 ≤ V) (fl : 1 ≤ F)
    (hj : (J:ℝ) ≤ F) (hf : 1+Real.log (N/(U+1) : ℕ) ≤ F)
    (cap : N ≤ 2^J*U) (src : ∀ t : ℝ, |t| ≤ X*R^30/H → PartnerBand.Source U N t V)
    (hb : b ≤ N) (save : R^10*(2*F^2*V) ≤ 1) :
    R^9*((∫ x in Icc X (2*X), window (sites a b c d)
      (weights sw odd U a b l r c d v w) H x ^2)/X) ≤ 4380*LogMean.constant X/π := by
  have rp : 0 < R := lt_of_lt_of_le (by positivity) hr
  have hp : 0 < H := lt_of_lt_of_le (by positivity) h
  have e := TailPower.product sw odd U a b l r c d v w n L R M X H hl hr m x left right
    xx h base scaleM N J F V hv fl hj hf cap src hb save
  rw [grouped] at e
  apply le_trans (mul_le_mul_of_nonneg_left (movingWindow _ _ (sitesPos a b c d) X H hp hx)
    (by positivity : 0 ≤ R^9))
  have j := e.2
  field_simp
  linarith

theorem uniqueSide (x H k : ℝ) :
    ¬ ((x < k ∧ k ≤ x+H) ∧ (x+H < k ∧ k ≤ x+H+H)) := by
  grind

def ticket (H k x : ℝ) : ℝ := if x < k ∧ k ≤ x+H then 1 else 0

theorem ticketMass (H k : ℝ) (h : 0 < H) :
    Integrable (ticket H k) ∧ (∫ x, ticket H k x) = H := by
  have e : ticket H k = (Ico (k-H) k).indicator (fun _ => (1:ℝ)) := by
    funext x
    simp only [ticket,indicator,mem_Ico]
    split_ifs <;> first | rfl | grind
  rw [e,integrable_indicator_iff measurableSet_Ico,integral_indicator measurableSet_Ico]
  constructor
  · exact (continuous_const.integrableOn_Icc).mono_set Ico_subset_Icc_self
  · rw [setIntegral_congr_set Ico_ae_eq_Icc,area _ _ _ (by linarith)]
    ring

theorem noOverspend (H k : ℝ) (h : 0 < H) (S : Set ℝ) :
    (∫ x in S, ticket H k x / H) ≤ 1 := by
  obtain ⟨i,e⟩ := ticketMass H k h
  rw [integral_div,div_le_iff₀ h,one_mul]
  exact (setIntegral_le_integral i (Eventually.of_forall fun x => by
    unfold ticket
    split <;> norm_num)).trans_eq e

theorem dyadicTransfer (P : Finset ℕ) (a : ℕ → ℝ) (p : ∀ k ∈ P, 0 < k)
    (X H D : ℝ) (hp : 0 < H) (u : H ≤ X) (d : 0 ≤ D)
    (bound : ∀ j : ℕ, TailPower.mass (X/H) (spec P a) j ≤ D*2^j) :
    (∫ x in Icc X (2*X), window P a H x ^2) / X ≤ 4380*D/(2*π) := by
  have b := (TailPower.total _ D (div_pos (hp.trans_le u) hp) d _ (specCont P a) bound).2
  apply (movingWindow P a p X H hp u).trans
  field_simp
  linarith

end Moving
#print axioms Moving.uniqueSide
#print axioms Moving.ticketMass
#print axioms Moving.noOverspend
#print axioms Moving.dyadicTransfer
#print axioms Moving.sitesPos
#print axioms Moving.grouped
#print axioms Moving.product
#print axioms Moving.winInt
#print axioms Moving.specInt
#print axioms Moving.movingWindow
#print axioms Moving.adjacent
#print axioms Moving.localCost
#print axioms Moving.assemble
#print axioms Moving.transfer
#print axioms Moving.variableShift
#print axioms Moving.atLog
#print axioms Moving.halfOpen
#print axioms Moving.area
#print axioms Moving.link
#print axioms Moving.boxInt
#print axioms Moving.boxBound
#print axioms Moving.good
#print axioms Moving.finiteInt
#print axioms Moving.logBudget
#print axioms Moving.slide
#print axioms Moving.square
#print axioms Moving.fixed
#print axioms Moving.waveInt
#print axioms Moving.transform
#print axioms Moving.translated
#print axioms Moving.normDen
#print axioms Moving.specCont
#print axioms Moving.ftCont
#print axioms Moving.atomInt
#print axioms Moving.atomBound
#print axioms Moving.primitive
#print axioms Moving.atomFT
#print axioms Moving.agree
#print axioms Moving.plancherel
