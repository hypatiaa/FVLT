import LogMean
open MeasureTheory Set Filter Topology
noncomputable section
namespace TailPower

def rad (Y : ℝ) (j : ℕ) := 2^j*Y
def ball (Y : ℝ) (j : ℕ) := Icc (-rad Y j) (rad Y j)
def wt (Y t : ℝ) := (Y / max Y |t|)^2
def density (Y : ℝ) (A : ℝ → ℂ) (t : ℝ) := wt Y t * ‖A t‖^2
def mass (Y : ℝ) (A : ℝ → ℂ) (j : ℕ) := FreqGate.power (ball Y j) A
def paid (Y : ℝ) (A : ℝ → ℂ) (j : ℕ) := ∫ t in ball Y j, density Y A t

theorem mono (Y : ℝ) (p : 0 < Y) : Monotone (ball Y) := by
  intro i j h
  have e : rad Y i ≤ rad Y j := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h) p.le
  exact Icc_subset_Icc (neg_le_neg e) e

theorem cover (Y : ℝ) (p : 0 < Y) : ⋃ j, ball Y j = univ := by
  apply eq_univ_of_forall
  intro t
  obtain ⟨j,h⟩ := pow_unbounded_of_one_lt (|t|/Y) (by norm_num : (1:ℝ) < 2)
  exact mem_iUnion.mpr ⟨j,abs_le.mp ((div_lt_iff₀ p).mp h).le⟩

theorem cont (Y : ℝ) (p : 0 < Y) (A : ℝ → ℂ) (a : Continuous A) :
    Continuous (density Y A) := by
  unfold density wt
  have nz (t : ℝ) : max Y |t| ≠ 0 := (p.trans_le (le_max_left _ _)).ne'
  fun_prop (disch := exact nz _)

theorem base (Y : ℝ) (p : 0 < Y) (A : ℝ → ℂ) : paid Y A 0 = mass Y A 0 := by
  unfold paid mass FreqGate.power
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have h : |t| ≤ Y := by simpa [rad] using (abs_le.mpr ht : |t| ≤ rad Y 0)
  simp [density,wt,max_eq_left h,p.ne']

theorem decay (Y : ℝ) (p : 0 < Y) (j : ℕ) (t : ℝ) (ht : t ∉ ball Y j) :
    (2^j:ℝ)^2 * wt Y t ≤ 1 := by
  have h : 2^j*Y < |t| := lt_of_not_ge fun e => ht (abs_le.mp e)
  have z := p.trans_le (le_max_left Y |t|)
  unfold wt
  rw [← mul_pow,← mul_div_assoc]
  exact pow_le_one₀ (by positivity) ((div_le_iff₀ z).mpr (by linarith [le_max_right Y |t|]))

theorem increment (Y : ℝ) (p : 0 < Y) (A : ℝ → ℂ) (a : Continuous A) (j : ℕ) :
    (2^j:ℝ)^2*(paid Y A (j+1)-paid Y A j) ≤ mass Y A (j+1)-mass Y A j := by
  have i : IntegrableOn (density Y A) (ball Y (j+1)) := (cont Y p A a).integrableOn_Icc
  have b : IntegrableOn (fun t => ‖A t‖^2) (ball Y (j+1)) := (a.norm.pow 2).integrableOn_Icc
  have s := mono Y p (Nat.le_succ j)
  have m : MeasurableSet (ball Y j) := measurableSet_Icc
  unfold paid mass FreqGate.power
  rw [← setIntegral_sdiff m i s,← setIntegral_sdiff m b s,← integral_const_mul]
  apply setIntegral_mono_on ((i.mono_set sdiff_subset).const_mul _) (b.mono_set sdiff_subset)
    (measurableSet_Icc.diff m)
  intro t ht
  rw [density,← mul_assoc]
  exact mul_le_of_le_one_left (sq_nonneg _) (decay Y p j t ht.2)

theorem account (Y D : ℝ) (p : 0 < Y) (A : ℝ → ℂ) (a : Continuous A)
    (bound : ∀ j : ℕ, mass Y A j ≤ D*2^j) (j : ℕ) :
    (2^j:ℝ)^2*paid Y A j ≤ 3*D*(2^j:ℝ)^2-3*D*2^j+mass Y A j := by
  induction j with
  | zero => rw [base Y p]; ring_nf; exact le_rfl
  | succ j ih =>
    have inc := increment Y p A a j
    have b := bound (j+1)
    rw [pow_succ (2:ℝ) j] at b ⊢
    linarith

theorem finite (Y D : ℝ) (p : 0 < Y) (d : 0 ≤ D) (A : ℝ → ℂ) (a : Continuous A)
    (bound : ∀ j : ℕ, mass Y A j ≤ D*2^j) (j : ℕ) : paid Y A j ≤ 3*D := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2^j:ℝ)^2)
  linarith [account Y D p A a bound j,bound j,show 0 ≤ D*2^j by positivity]

theorem exhaust (Y : ℝ) (p : 0 < Y) (f : ℝ → ℝ) (c : Continuous f) (nn : ∀ t, 0 ≤ f t)
    (K : ℝ) (k : 0 ≤ K) (b : ∀ j, (∫ t in ball Y j, f t) ≤ K) :
    Integrable f ∧ (∫ t, f t) ≤ K := by
  let g := fun t => ENNReal.ofReal (f t)
  let step := fun j => (ball Y j).indicator g
  have sm (j : ℕ) : Measurable (step j) := c.measurable.ennreal_ofReal.indicator measurableSet_Icc
  have inc : Monotone step := by
    intro i j h t
    by_cases e : t ∈ ball Y i
    · simp [step,e,mono Y p h e]
    · simp [step,e]
  have eq (t : ℝ) : g t = ⨆ j, step j t := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp (show t ∈ ⋃ j, ball Y j by rw [cover Y p]; trivial)
    apply le_antisymm
    · exact le_iSup_of_le j (by simp [step,hj])
    · exact iSup_le fun i => by by_cases h : t ∈ ball Y i <;> simp [step,h]
  have e : (∫⁻ t, g t) ≤ ENNReal.ofReal K := by
    simp_rw [eq]
    rw [lintegral_iSup sm inc]
    apply iSup_le
    intro j
    unfold step g ball
    rw [lintegral_indicator measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal (c.integrableOn_Icc) (Eventually.of_forall nn)]
    exact ENNReal.ofReal_le_ofReal (b j)
  have u : 0 ≤ᵐ[volume] f := Eventually.of_forall nn
  refine ⟨⟨c.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal u).mpr
    (e.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae u c.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal k e

theorem total (Y D : ℝ) (p : 0 < Y) (d : 0 ≤ D) (A : ℝ → ℂ) (a : Continuous A)
    (bound : ∀ j : ℕ, mass Y A j ≤ D*2^j) :
    Integrable (density Y A) ∧ (∫ t, density Y A t) ≤ 3*D := by
  exact exhaust Y p _ (cont Y p A a) (fun t => by unfold density wt; positivity)
    _ (by positivity) (finite Y D p d A a bound)

theorem transfer (X H R C : ℝ) (x : 0 < X) (h : 0 < H) (r : 0 < R) (c : 0 ≤ C)
    (A : ℝ → ℂ) (a : Continuous A)
    (bound : ∀ T : ℝ, X/H ≤ T → R^9*FreqGate.power (Icc (-T) T) A ≤ 2*C*(T/X*H)) :
    Integrable (density (X/H) A) ∧ R^9*(∫ t, density (X/H) A t) ≤ 6*C := by
  have p := div_pos x h
  have u (j : ℕ) : mass (X/H) A j ≤ 2*C/R^9*2^j := by
    have b := bound (rad (X/H) j) (le_mul_of_one_le_left p.le (one_le_pow₀ (by norm_num)))
    change R^9*mass (X/H) A j ≤ _ at b
    apply le_of_mul_le_mul_left _ (show 0 < R^9 by positivity)
    apply b.trans_eq
    unfold rad
    field_simp
  obtain ⟨i,e⟩ := total (X/H) _ p (by positivity) A a u
  refine ⟨i,(mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ R^9)).trans_eq ?_⟩
  field_simp
  ring

theorem product (sw odd : Bool) (U a b l r c d v w : ℕ) (n L R M X H : ℝ)
    (hl : 2 ≤ L) (hr : L^3 ≤ R)
    (m : 1 ≤ M) (x : M ≤ X)
    (left : ∀ k ∈ Finset.Ioc a b, M ≤ k ∧ (k:ℝ) ≤ 2*M)
    (right : ∀ k ∈ Finset.Ioc c d, X/M ≤ 3*k ∧ (k:ℝ) ≤ 3*(X/M))
    (xx : X ≤ 2*n) (h : R^9 ≤ H) (base : Real.sqrt n ≤ 64*H*L^24)
    (scaleM : M ≤ Real.sqrt X)
    (N J : ℕ) (F V : ℝ) (hv : 0 ≤ V) (fl : 1 ≤ F)
    (hj : (J:ℝ) ≤ F) (hf : 1+Real.log (N/(U+1) : ℕ) ≤ F)
    (cap : N ≤ 2^J*U) (src : ∀ t : ℝ, |t| ≤ X*R^30/H → PartnerBand.Source U N t V)
    (hb : b ≤ N) (save : R^10*(2*F^2*V) ≤ 1) :
    let A := fun t => FreqGate.first sw odd U a b l r t * FreqGate.first (!sw) odd U c d v w t
    Integrable (density (X/H) A) ∧ R^9*(∫ t, density (X/H) A t) ≤ 6*LogMean.constant X := by
  have xp : 0 < X := by linarith
  have rp : 0 < R := lt_of_lt_of_le (by positivity) hr
  have hp : 0 < H := lt_of_lt_of_le (by positivity) h
  have cn : 0 ≤ LogMean.constant X := by
    have g := Real.log_nonneg (by linarith : 1 ≤ 6*X)
    unfold LogMean.constant
    positivity
  apply transfer X H R _ xp hp rp cn _
    ((LogMean.smooth sw odd U a b l r).mul (LogMean.smooth (!sw) odd U c d v w))
  intro T ht
  have u : 1 ≤ T/X*H := by
    rw [div_mul_eq_mul_div,le_div_iff₀ xp,one_mul]
    exact (div_le_iff₀ hp).mp ht
  exact LogMean.dyadic sw odd U a b l r c d v w n L R M X H T _ measurableSet_Icc
    hl hr m x ((div_pos xp hp).le.trans ht) (Subset.refl _) left right xx h base u scaleM
    N J F V hv fl hj hf cap src hb save

theorem logShift (X H x : ℝ) (p : 0 < X) (h : 0 < H) (lo : X ≤ x) :
    0 ≤ Real.log (x+H)-Real.log x ∧ Real.log (x+H)-Real.log x ≤ H/X ∧
    Real.exp (Real.log (x+H)-Real.log x) = (x+H)/x := by
  have q := p.trans_le lo
  have z := add_pos q h
  rw [← Real.log_div z.ne' q.ne',Real.exp_log (div_pos z q)]
  have a : (x+H)/x = 1+H/x := by field_simp
  exact ⟨Real.log_nonneg ((one_le_div q).mpr (by linarith)),
    (Real.log_le_sub_one_of_pos (div_pos z q)).trans (by linarith [div_le_div_of_nonneg_left h.le p lo]),rfl⟩

def shift (s t : ℝ) := Complex.exp (↑(s*t)*Complex.I)-1

theorem phase (s t : ℝ) : ‖shift s t‖ ≤ 2 ∧ ‖shift s t‖ ≤ 2*|s*t| := by
  have e : ‖shift s t‖ ≤ 2 := by
    unfold shift
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_exp_ofReal_mul_I,norm_one]
    norm_num
  refine ⟨e,?_⟩
  rcases le_total |s*t| 1 with a|a
  · have z : ‖(↑(s*t):ℂ)*Complex.I‖ = |s*t| := by simp
    exact (Complex.norm_exp_sub_one_le (z.trans_le a)).trans_eq (by rw [z])
  · linarith

theorem multiplier (Y s t : ℝ) (p : 1 ≤ Y) (h : |s| ≤ 1/Y) :
    (Y^2*‖shift s t‖^2+1)/(1+t^2) ≤ 5*wt Y t := by
  have y : 0 < Y := by linarith
  obtain ⟨e,f⟩ := phase s t
  rw [div_le_iff₀ (by positivity)]
  unfold wt
  rcases le_total |t| Y with z|z
  · rw [max_eq_left z,div_self y.ne']
    have u : Y*‖shift s t‖ ≤ 2*|t| := by
      rw [abs_mul] at f
      nlinarith [mul_le_mul_of_nonneg_right ((le_div_iff₀ y).mp h) (abs_nonneg t)]
    nlinarith [pow_le_pow_left₀ (by positivity) u 2,sq_abs t]
  · rw [max_eq_right z,div_pow,sq_abs]
    have b : 0 < t^2 := by rw [← sq_abs]; exact pow_pos (y.trans_le z) _
    rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ b]
    have g : Y^2*‖shift s t‖^2+1 ≤ 5*Y^2 := by
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) e 2) (sq_nonneg Y)]
    nlinarith [mul_le_mul_of_nonneg_right g b.le]

def shifted (Y s : ℝ) (A : ℝ → ℂ) (t : ℝ) :=
  (Y^2*‖shift s t‖^2+1)/(1+t^2)*‖A t‖^2

theorem shiftIntegral (Y s : ℝ) (p : 1 ≤ Y) (h : |s| ≤ 1/Y) (A : ℝ → ℂ) (a : Continuous A)
    (i : Integrable (density Y A)) :
    Integrable (shifted Y s A) ∧ (∫ t, shifted Y s A t) ≤ 5*(∫ t, density Y A t) := by
  have e (t : ℝ) : shifted Y s A t ≤ 5*density Y A t := by
    unfold shifted density
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (multiplier Y s t p h) (sq_nonneg _)
  have b : Integrable (shifted Y s A) := by
    apply (i.const_mul 5).mono_nonneg
    · exact (show Continuous (shifted Y s A) by
        unfold shifted shift
        fun_prop (disch := intros; positivity)).aestronglyMeasurable
    · exact Eventually.of_forall fun t => by unfold shifted; positivity
    · exact Eventually.of_forall e
  exact ⟨b,(integral_mono b (i.const_mul 5) e).trans_eq (integral_const_mul _ _)⟩

theorem endpoints (G : ℝ → ℝ) (x H : ℝ) (p : 0 < x) (h : 0 < H) :
    (G (x+H) - G x)/H = (x+H)/H * (G (x+H)/(x+H)-G x/x) + G x/x := by
  field_simp
  ring

theorem bridge (u v w : ℝ) :
    (v-u)^2 ≤ 2*((w-u)^2+(w-v)^2) := by nlinarith [sq_nonneg (2*w-u-v)]

end TailPower
#print axioms TailPower.shiftIntegral
#print axioms TailPower.endpoints
#print axioms TailPower.bridge
#print axioms TailPower.phase
#print axioms TailPower.multiplier
#print axioms TailPower.product
#print axioms TailPower.logShift
#print axioms TailPower.transfer
#print axioms TailPower.account
#print axioms TailPower.finite
#print axioms TailPower.exhaust
#print axioms TailPower.total
#print axioms TailPower.mono
#print axioms TailPower.cover
#print axioms TailPower.cont
#print axioms TailPower.base
#print axioms TailPower.decay
#print axioms TailPower.increment
