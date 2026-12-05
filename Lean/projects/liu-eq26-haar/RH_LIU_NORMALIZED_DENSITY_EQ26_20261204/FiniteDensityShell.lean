import Mathlib

/-!
# The exterior skew shells in Liu, equation (26)

The finite quotient and the normalized Haar proofs both derive orthogonality
by translation. The linear character law, polarization identity and the
nontriviality test off the conductor come from the local model. The shell
estimate uses the normalized skew-shell volume and the conductor mass supplied
by the local arithmetic.
-/

open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace Liu.FiniteDensityShell

section FiniteQuotient

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- Translation by a point at which the character is nontrivial forces the sum to vanish. -/
theorem sum_character_eq_zero (χ : A → ℂ)
    (hχ : ∀ a b, χ (a + b) = χ a * χ b)
    {a : A} (ha : χ a ≠ 1) : ∑ x, χ x = 0 := by
  classical
  have htranslate : (∑ x, χ (a + x)) = ∑ x, χ x :=
    Equiv.sum_comp (Equiv.addLeft a) χ
  have hfixed : χ a * (∑ x, χ x) = ∑ x, χ x := by
    simpa only [hχ, ← Finset.mul_sum] using htranslate
  have hzero : (χ a - 1) * (∑ x, χ x) = 0 := by
    rw [sub_mul, one_mul, hfixed, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ha)

/-- The probability-normalized average of the phase on the finite vector quotient. -/
noncomputable def average (f : A → ℂ) : ℂ := (∑ x, f x) / (Fintype.card A : ℂ)

/-- Squaring first restricts the difference sum to the supplied conductor set.
The phase `c` may include the cross term from translating the original box. -/
theorem norm_average_sq_le_conductor_mass (f c : A → ℂ) (χ : A → A → ℂ)
    (S : Finset A) (hc : ∀ d, ‖c d‖ = 1)
    (hpolar : ∀ d x, f (d + x) * star (f x) = c d * χ d x)
    (hχ : ∀ d a b, χ d (a + b) = χ d a * χ d b)
    (hcond : ∀ d, d ∉ S → ∃ a, χ d a ≠ 1)
    (hunit : ∀ d x, ‖χ d x‖ ≤ 1) :
    ‖average f‖ ^ 2 ≤ (S.card : ℝ) / (Fintype.card A : ℝ) := by
  classical
  let C : A → ℂ := fun d => ∑ x, f (d + x) * star (f x)
  have hC : ∀ d, C d = c d * ∑ x, χ d x := fun d => by
    simp only [C, hpolar, Finset.mul_sum]
  have hoff : ∀ d, d ∉ S → C d = 0 := by
    intro d hd
    obtain ⟨a, ha⟩ := hcond d hd
    rw [hC, sum_character_eq_zero (χ d) (hχ d) ha, mul_zero]
  have htotal : (∑ d, C d) = (∑ x, f x) * star (∑ x, f x) := by
    dsimp only [C]
    rw [Finset.sum_comm, star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul]
    exact congrArg (fun z : ℂ => z * star (f x))
      (Equiv.sum_comp (Equiv.addRight x) f)
  have hsum : ‖∑ x, f x‖ ^ 2 ≤ (S.card : ℝ) * (Fintype.card A : ℝ) := by
    calc
      ‖∑ x, f x‖ ^ 2 = ‖∑ d, C d‖ := by rw [htotal, norm_mul, norm_star, pow_two]
      _ = ‖∑ d ∈ S, C d‖ := by
        rw [Finset.sum_subset (Finset.subset_univ S) (fun d _ hd => hoff d hd)]
      _ ≤ ∑ d ∈ S, ‖C d‖ := norm_sum_le _ _
      _ ≤ ∑ _d ∈ S, (Fintype.card A : ℝ) := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [hC, norm_mul, hc, one_mul]
        calc
          ‖∑ x, χ d x‖ ≤ ∑ x, ‖χ d x‖ := norm_sum_le _ _
          _ ≤ ∑ _x : A, (1 : ℝ) := Finset.sum_le_sum fun x _ => hunit d x
          _ = (Fintype.card A : ℝ) := by simp
      _ = _ := by simp [nsmul_eq_mul]
  have hn : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
  calc
    ‖average f‖ ^ 2 = ‖∑ x, f x‖ ^ 2 / (Fintype.card A : ℝ) ^ 2 := by
      rw [average, norm_div, Complex.norm_natCast, div_pow]
    _ ≤ ((S.card : ℝ) * (Fintype.card A : ℝ)) / (Fintype.card A : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hsum (by positivity)
    _ = _ := by field_simp

end FiniteQuotient

section Haar

variable {A : Type*} [AddCommGroup A] [MeasurableSpace A] [MeasurableAdd A]
variable (μ : Measure A) [μ.IsAddLeftInvariant]

/-- A nontrivial additive character has zero integral for the invariant measure. -/
theorem integral_character_eq_zero (χ : A → ℂ)
    (hχ : ∀ a b, χ (a + b) = χ a * χ b) {a : A} (ha : χ a ≠ 1) :
    (∫ x, χ x ∂μ) = 0 := by
  have htranslate : (∫ x, χ (a + x) ∂μ) = ∫ x, χ x ∂μ :=
    integral_add_left_eq_self χ a
  have hfixed : χ a * (∫ x, χ x ∂μ) = ∫ x, χ x ∂μ := by
    simpa only [hχ, integral_const_mul] using htranslate
  have hzero : (χ a - 1) * (∫ x, χ x ∂μ) = 0 := by
    rw [sub_mul, one_mul, hfixed, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ha)

/-- Over a compact frequency subgroup the integral is the subgroup's Haar mass on its
annihilator and zero outside it. The volume normalization enters only in the trivial case. -/
theorem integral_character_eq_mass_on_annihilator [IsFiniteMeasure μ] (χ : A → ℂ)
    (hχ : ∀ a b, χ (a + b) = χ a * χ b) :
    ((∀ x, χ x = 1) → (∫ x, χ x ∂μ) = (μ.real Set.univ : ℂ)) ∧
    ((∃ x, χ x ≠ 1) → (∫ x, χ x ∂μ) = 0) := by
  constructor
  · intro h
    have he : χ = fun _ => 1 := funext h
    rw [he, integral_const, Complex.real_smul, mul_one]
  · rintro ⟨a, ha⟩
    exact integral_character_eq_zero μ χ hχ ha

variable [IsProbabilityMeasure μ] [MeasurableAdd₂ A]

/-- Weyl squaring on the normalized additive Haar box. Measurability and the
unit norm of the phase give the product integrability needed for Fubini. -/
theorem haar_weyl_squaring (f : A → ℂ) (hf : Measurable f) (hf_norm : ∀ x, ‖f x‖ = 1) :
    ‖∫ x, f x ∂μ‖ ^ 2 = ‖∫ d, ∫ x, f (x + d) * conj (f x) ∂μ ∂μ‖ := by
  have hmeas : Measurable (fun z : A × A => f (z.2 + z.1) * conj (f z.2)) :=
    (hf.comp (measurable_snd.add measurable_fst)).mul
      (Complex.continuous_conj.measurable.comp (hf.comp measurable_snd))
  have hprod : Integrable (fun z : A × A => f (z.2 + z.1) * conj (f z.2)) (μ.prod μ) := by
    refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun z => by simp [hf_norm]
  have htotal :
      (∫ d, ∫ x, f (x + d) * conj (f x) ∂μ ∂μ) =
        (∫ x, f x ∂μ) * conj (∫ x, f x ∂μ) := by
    rw [integral_integral_swap hprod, ← integral_conj, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change (∫ d, f (x + d) * conj (f x) ∂μ) = (∫ d, f d ∂μ) * conj (f x)
      rw [integral_mul_const, integral_add_left_eq_self]
  rw [htotal, norm_mul, Complex.norm_conj, pow_two]

/-- The squared normalized local integral is bounded by the Haar mass of the
conductor. The conductor input says a test vector witnesses nontriviality for
each difference outside `S`. This is the use of the local self-dual pairing.
No finite-quotient presentation of the Haar box is required. -/
theorem norm_haar_integral_sq_le_conductor_mass (f c : A → ℂ) (χ : A → A → ℂ)
    (hf : Measurable f) (hf_norm : ∀ x, ‖f x‖ = 1) {S : Set A}
    (hS : MeasurableSet S) (hc : ∀ d, ‖c d‖ = 1)
    (hpolar : ∀ d x, f (x + d) * conj (f x) = c d * χ d x)
    (hχ : ∀ d a b, χ d (a + b) = χ d a * χ d b)
    (hcond : ∀ d, d ∉ S → ∃ a, χ d a ≠ 1) (hunit : ∀ d x, ‖χ d x‖ ≤ 1) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ μ.real S := by
  let C : A → ℂ := fun d => ∫ x, f (x + d) * conj (f x) ∂μ
  have hC : ∀ d, C d = c d * ∫ x, χ d x ∂μ := fun d => by
    simp only [C, hpolar, integral_const_mul]
  have hbound : ∀ d, ‖C d‖ ≤ S.indicator (fun _ => (1 : ℝ)) d := by
    intro d
    rw [hC]
    by_cases hd : d ∈ S
    · rw [Set.indicator_of_mem hd, norm_mul, hc, one_mul]
      have h := norm_integral_le_of_norm_le_const (μ := μ)
        (Filter.Eventually.of_forall (hunit d))
      simpa [Measure.real_def] using h
    · obtain ⟨a, ha⟩ := hcond d hd
      rw [Set.indicator_of_notMem hd, integral_character_eq_zero μ (χ d) (hχ d) ha,
        mul_zero, norm_zero]
  have hI : Integrable (S.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hS
  calc
    ‖∫ x, f x ∂μ‖ ^ 2 = ‖∫ d, C d ∂μ‖ := haar_weyl_squaring μ f hf hf_norm
    _ ≤ ∫ d, S.indicator (fun _ => (1 : ℝ)) d ∂μ :=
      norm_integral_le_of_norm_le hI (Filter.Eventually.of_forall hbound)
    _ = μ.real S := by rw [integral_indicator hS, setIntegral_one_eq_measureReal]

end Haar

/-- The normalized Haar volume at skew valuation `-j`. -/
noncomputable def shellVolume (q : ℝ) (j : ℕ) : ℝ := (1 - q⁻¹) * q ^ j

/-- The local square bound `q^(-2*j*rank)` gives the absolute shell bound
`(1 - q⁻¹) * q^(-j*(rank-1))`. Here `k` is the rank minus one. -/
theorem exterior_shell_bound {q a : ℝ} (hq : 1 < q) (ha : 0 ≤ a) (j k : ℕ)
    (hsq : a ^ 2 ≤ (q⁻¹) ^ (2 * j * (k + 1))) :
    shellVolume q j * a ≤ (1 - q⁻¹) * ((q⁻¹) ^ k) ^ j := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hi : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hpow : (q⁻¹) ^ (2 * j * (k + 1)) = ((q⁻¹) ^ (j * (k + 1))) ^ 2 := by
    rw [show 2 * j * (k + 1) = j * (k + 1) * 2 by ring, pow_mul]
  rw [hpow] at hsq
  have hamb : a ≤ (q⁻¹) ^ (j * (k + 1)) :=
    (sq_le_sq₀ ha (by positivity)).mp hsq
  have hvol : 0 ≤ shellVolume q j :=
    mul_nonneg (sub_nonneg.mpr hi.le) (by positivity)
  have hcancel : q ^ j * (q⁻¹) ^ j = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hq0.ne', one_pow]
  calc
    shellVolume q j * a ≤ shellVolume q j * (q⁻¹) ^ (j * (k + 1)) :=
      mul_le_mul_of_nonneg_left hamb hvol
    _ = (1 - q⁻¹) * ((q⁻¹) ^ k) ^ j * (q ^ j * (q⁻¹) ^ j) := by
      unfold shellVolume
      rw [Nat.mul_add, Nat.mul_one, pow_add, Nat.mul_comm j k, pow_mul]
      ring
    _ = _ := by rw [hcancel, mul_one]

/-- Integrate the pointwise bound in absolute value over a measurable skew
shell. The local shell measure and squared conductor bound are explicit inputs. -/
theorem integral_norm_exterior_shell_bound {B : Type*} [MeasurableSpace B]
    (ν : Measure B) {E : Set B} (hE : MeasurableSet E) (hfin : ν E < ⊤)
    {q : ℝ} (hq : 1 < q) (j k : ℕ) (G : B → ℂ) (hG : Measurable G)
    (hvol : ν.real E = shellVolume q j)
    (hsq : ∀ b ∈ E, ‖G b‖ ^ 2 ≤ (q⁻¹) ^ (2 * j * (k + 1))) :
    IntegrableOn (fun b => ‖G b‖) E ν ∧
      (∫ b in E, ‖G b‖ ∂ν) ≤ (1 - q⁻¹) * ((q⁻¹) ^ k) ^ j := by
  have : IsFiniteMeasure (ν.restrict E) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  let a : ℝ := (q⁻¹) ^ (j * (k + 1))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hpow : a ^ 2 = (q⁻¹) ^ (2 * j * (k + 1)) := by
    dsimp [a]
    rw [show 2 * j * (k + 1) = j * (k + 1) * 2 by ring]
    exact (pow_mul _ _ _).symm
  have hae : ∀ᵐ b ∂ν.restrict E, ‖G b‖ ≤ a :=
    (ae_restrict_mem hE).mono fun b hb => (sq_le_sq₀ (norm_nonneg _) ha).mp
      (by simpa only [hpow] using hsq b hb)
  have hint : Integrable (fun b => ‖G b‖) (ν.restrict E) := by
    refine (integrable_const a).mono' hG.norm.aestronglyMeasurable ?_
    exact hae.mono fun b hb => by simpa only [norm_norm] using hb
  refine ⟨hint, ?_⟩
  calc
    (∫ b in E, ‖G b‖ ∂ν) ≤ ∫ _ in E, a ∂ν :=
      integral_mono_ae hint (integrable_const a) hae
    _ = shellVolume q j * a := by rw [setIntegral_const, smul_eq_mul, hvol]
    _ ≤ _ := exterior_shell_bound hq ha j k hpow.le

/-- A finite or infinite exterior shell family is summable, with the integral
box plus the exterior controlled by Liu's local Euler factor. The shell family
is indexed by `j + 1` so it excludes the integral box. -/
theorem exterior_tsum_le_euler_factor {q box : ℝ} (hq : 1 < q) {k : ℕ} (hk : 0 < k)
    (hbox : box ≤ 1) {s : ℕ → ℝ} (hs0 : ∀ j, 0 ≤ s j)
    (hs : ∀ j, s j ≤ (1 - q⁻¹) * ((q⁻¹) ^ k) ^ (j + 1)) :
    Summable s ∧ box + ∑' j, s j ≤ (1 - (q⁻¹) ^ k)⁻¹ := by
  let r : ℝ := (q⁻¹) ^ k
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hi : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := pow_lt_one₀ (by positivity) hi hk.ne'
  have hs' : ∀ j, s j ≤ r * r ^ j := by
    intro j
    refine (hs j).trans ?_
    change (1 - q⁻¹) * r ^ (j + 1) ≤ r * r ^ j
    rw [pow_succ']
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (sub_le_self 1 (inv_nonneg.mpr hq0.le))
        (mul_nonneg hr0 (pow_nonneg hr0 j))
  have hgeom := (summable_geometric_of_lt_one hr0 hr1).mul_left r
  have hsum : Summable s := .of_nonneg_of_le hs0 hs' hgeom
  refine ⟨hsum, ?_⟩
  calc
    box + ∑' j, s j ≤ 1 + ∑' j, r * r ^ j :=
      add_le_add hbox (hsum.tsum_le_tsum hs' hgeom)
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
      change 1 + r * (1 - r)⁻¹ = (1 - r)⁻¹
      field_simp [sub_ne_zero.mpr hr1.ne']
      ring

end Liu.FiniteDensityShell
