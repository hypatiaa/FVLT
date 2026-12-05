import LocalMatrixHaar
import SemilocalInvariantHaar
import Mathlib.Analysis.SpecificLimits.Normed

/-! Additive Haar and normalized fixed-norm shells for nonsplit unitary matrices. -/

open Matrix MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology

namespace Liu.NonsplitUnitary

-- Both instances are needed by the Haar uniqueness and change-of-variables
-- lemmas, although they agree on finiteness of compact sets.
set_option linter.overlappingInstances false

section Ambient

variable {L : Type*} [NontriviallyNormedField L] [MeasurableSpace L] [BorelSpace L]
  [ProperSpace L] [LocallyCompactSpace L]

set_option linter.overlappingInstances false in
/-- A unit of norm one preserves the scalar Haar modular character.  Compare
the pushforward measure on the compact closed unit ball. -/
theorem haarChar_eq_one_of_norm (μ : Measure L) [μ.IsAddHaarMeasure] [Regular μ]
    (a : Lˣ) (ha : ‖(a : L)‖ = 1) : distribHaarChar L a⁻¹ = 1 := by
  let B := Metric.closedBall (0 : L) 1
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hpos : μ B ≠ 0 :=
    (measure_pos_of_mem_nhds μ (Metric.closedBall_mem_nhds (0 : L) zero_lt_one)).ne'
  have hfin : μ B ≠ ⊤ := (isCompact_closedBall (0 : L) 1).measure_lt_top.ne
  have hpre : (fun x : L => (a : L) * x) ⁻¹' B = B := by
    ext x
    change dist ((a : L) * x) 0 ≤ 1 ↔ dist x 0 ≤ 1
    simp only [dist_zero_right, norm_mul, ha, one_mul]
  have hmap : Measure.map (fun x : L => (a : L) * x) μ =
      distribHaarChar L a⁻¹ • μ := by
    simpa only [add_zero] using Liu.WeightedHaar.map_affine_haar μ a 0
  have h := congrArg (fun ν : Measure L => ν B) hmap
  change Measure.map (fun x : L => (a : L) * x) μ B =
    (distribHaarChar L a⁻¹ • μ) B at h
  have hmeas : Measurable (fun x : L => (a : L) * x) := measurable_id.const_mul _
  rw [Measure.map_apply hmeas hB, hpre] at h
  change μ B = (distribHaarChar L a⁻¹ : ℝ≥0∞) * μ B at h
  have h' : 1 * μ B = (distribHaarChar L a⁻¹ : ℝ≥0∞) * μ B := by
    simpa only [one_mul] using h
  exact ENNReal.coe_eq_one.mp ((ENNReal.mul_left_inj hpos hfin).mp h').symm

section Conjugation

variable [StarRing L]

omit [MeasurableSpace L] [BorelSpace L] [ProperSpace L] [LocallyCompactSpace L] in
/-- Continuity of conjugation suffices: both sides of a conjugate-product-one
pair have norm one. If one side had norm below one, its powers and their
conjugates would both converge to zero. -/
theorem norm_eq_one_of_star_mul (hstar : Continuous (star : L → L))
    (d : L) (hd : star d * d = 1) : ‖d‖ = 1 := by
  have hsmall (x : L) (hx : ‖x‖ < 1) : ‖star x‖ < 1 := by
    apply tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
    have ht : Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 (0 : L)) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx
    have hs : Tendsto star (𝓝 (0 : L)) (𝓝 (star (0 : L))) := hstar.continuousAt
    simpa only [Function.comp_def, star_pow, star_zero] using hs.comp ht
  have hm : ‖star d‖ * ‖d‖ = (1 : ℝ) := by
    simpa only [norm_mul, norm_one] using congrArg norm hd
  by_contra hs
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · have hs' := mul_le_mul_of_nonneg_right (hsmall d hlt).le (norm_nonneg d)
    linarith
  · have hlt : ‖star d‖ < 1 := by
      by_contra! hl
      have hs' := mul_le_mul_of_nonneg_right hl (norm_nonneg d)
      linarith
    have hs' := hsmall (star d) hlt
    rw [star_star] at hs'
    linarith

end Conjugation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [StarRing L]

omit [MeasurableSpace L] [BorelSpace L] [ProperSpace L] [LocallyCompactSpace L] in
/-- Determinant of an isometry for an invertible Hermitian form has conjugate
product one. The hypothesis is the matrix group relation itself. -/
theorem det_star_mul_det_of_hermitian (J A : Matrix ι ι L) (hJ : J.det ≠ 0)
    (hA : Aᴴ * J * A = J) : star A.det * A.det = 1 := by
  have h := congrArg Matrix.det hA
  rw [det_mul, det_mul, det_conjTranspose] at h
  apply mul_left_cancel₀ hJ
  calc
    J.det * (star A.det * A.det) = star A.det * J.det * A.det := by ring
    _ = J.det := h
    _ = J.det * 1 := (mul_one _).symm

omit [ProperSpace L] [LocallyCompactSpace L] [BorelSpace L] [DecidableEq ι] [StarRing L] in
private theorem measurable_mulVec [MeasurableAdd₂ L] (A : Matrix ι ι L)
    (hMul : ∀ a : L, Measurable (fun x : L => a * x)) : Measurable A.mulVec := by
  apply Measurable.of_eval
  intro i
  change Measurable (fun x : ι → L => ∑ j, A i j * x j)
  exact Finset.measurable_sum _ fun j _ => (hMul _).comp (measurable_pi_apply j)

omit [LocallyCompactSpace L] in
set_option linter.overlappingInstances false in
/-- Preservation of the actual ambient product Haar for a nonsplit local
unitary matrix, using the continuous conjugation of the local field. -/
theorem measurePreserving_hermitianMulVec [MeasurableAdd₂ L]
    (μ : Measure L) [μ.IsAddHaarMeasure] [Regular μ] [SigmaFinite μ]
    (J A : Matrix ι ι L) (hJ : J.det ≠ 0) (hA : Aᴴ * J * A = J)
    (hstar : Continuous (star : L → L)) :
    MeasurePreserving A.mulVec (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ) := by
  have hdet := det_star_mul_det_of_hermitian J A hJ hA
  have hn' : ‖A.det‖ = 1 := norm_eq_one_of_star_mul hstar A.det hdet
  have hA0 : A.det ≠ 0 := by
    intro h
    simp [h] at hdet
  have hchar := haarChar_eq_one_of_norm μ (Units.mk0 A.det hA0) hn'
  refine ⟨measurable_mulVec A (fun a => measurable_id.const_mul a), ?_⟩
  change Measure.map (toLin' A) (Measure.pi fun _ : ι => μ) = Measure.pi fun _ : ι => μ
  rw [Liu.FloorHaar.map_matrix_product_haar_eq_smul μ A hA0, hchar, ENNReal.coe_one, one_smul]

end Ambient

section Shell

variable {K L ι : Type*} [Field K] [NontriviallyNormedField L] [StarRing L] [Algebra K L]
  [Fintype ι] [DecidableEq ι]

/-- The norm in the chosen Gram basis, valued here in the extension field. -/
def hermitianNorm (J : Matrix ι ι L) (x : ι → L) : L :=
  (star x) ⬝ᵥ (J *ᵥ x)

omit [Field K] [Algebra K L] [DecidableEq ι] in
/-- The matrix relation preserves the original coordinate norm. -/
theorem hermitianNorm_mulVec (J A : Matrix ι ι L) (hA : Aᴴ * J * A = J) (x : ι → L) :
    hermitianNorm J (A *ᵥ x) = hermitianNorm J x := by
  have hs : star (A *ᵥ x) = A.map star *ᵥ star x := by
    ext j
    simp [Matrix.mulVec, dotProduct, star_mul, mul_comm]
  unfold hermitianNorm
  rw [hs, dotProduct_comm (A.map star *ᵥ star x),
    ← dotProduct_transpose_mulVec (A.map star), mulVec_mulVec, mulVec_mulVec]
  change (star x) ⬝ᵥ ((Aᴴ * J * A) *ᵥ x) = _
  rw [hA]

omit [DecidableEq ι] in
/-- Scalar normalization has the exact square law for the Hermitian norm.
The multiplier belongs to the fixed base field. -/
theorem hermitianNorm_base_smul (J : Matrix ι ι L)
    (hfixed : ∀ a : K, star (algebraMap K L a) = algebraMap K L a) (a : K) (x : ι → L) :
    hermitianNorm J (algebraMap K L a • x) = algebraMap K L (a ^ 2) * hermitianNorm J x := by
  have hs : star (algebraMap K L a • x) = algebraMap K L a • star x := by
    ext j
    change star ((algebraMap K L a) * x j) = (algebraMap K L a) * star (x j)
    rw [star_mul, hfixed, mul_comm]
  unfold hermitianNorm
  rw [hs, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    map_pow, pow_two, mul_assoc]

/-- Normalize using the fixed-field scalar attached to the vector's norm value. -/
def normalizeHermitian (Q : (ι → L) → K) (c : K → K) (x : ι → L) : ι → L :=
  (algebraMap K L (c (Q x))) • x

omit [DecidableEq ι] in
/-- The fixed-field quadratic equation sends the vector to the target norm. -/
theorem normalizeHermitian_sets_norm (J : Matrix ι ι L) (Q : (ι → L) → K) (c : K → K)
    (hQ : ∀ x, algebraMap K L (Q x) = hermitianNorm J x)
    (hfixed : ∀ a : K, star (algebraMap K L a) = algebraMap K L a)
    (x : ι → L) (β : K) (hc : c (Q x) ^ 2 * Q x = β) :
    Q (normalizeHermitian Q c x) = β := by
  apply (algebraMap K L).injective
  rw [hQ, normalizeHermitian, hermitianNorm_base_smul J hfixed, ← hQ, ← map_mul, hc]

omit [DecidableEq ι] in
/-- Norm preservation implies exact equivariance of the normalization. -/
theorem normalizeHermitian_commutes (J A : Matrix ι ι L) (hA : Aᴴ * J * A = J)
    (Q : (ι → L) → K) (c : K → K)
    (hQ : ∀ x, algebraMap K L (Q x) = hermitianNorm J x) (x : ι → L) :
    A *ᵥ normalizeHermitian Q c x = normalizeHermitian Q c (A *ᵥ x) := by
  have hnorm : Q (A *ᵥ x) = Q x :=
    (algebraMap K L).injective (by rw [hQ, hQ, hermitianNorm_mulVec J A hA])
  rw [normalizeHermitian, normalizeHermitian, hnorm, mulVec_smul]

variable [MeasurableSpace K] [MeasurableSpace L] [BorelSpace L]
  [ProperSpace L] [MeasurableAdd₂ L] [MeasurableMul₂ L]

set_option linter.overlappingInstances false in
/-- The ambient pushforward of a normalized shell is invariant under the
original nonsplit unitary matrix action. -/
theorem measurePreserving_normalizedHermitianShell
    (μ : Measure L) [μ.IsAddHaarMeasure] [Regular μ] [SigmaFinite μ]
    (J A : Matrix ι ι L) (hJ : J.det ≠ 0) (hA : Aᴴ * J * A = J)
    (hstar : Continuous (star : L → L))
    (Q : (ι → L) → K) (c : K → K) (hQ : ∀ x, algebraMap K L (Q x) = hermitianNorm J x)
    (hQmeas : Measurable Q) (hcmeas : Measurable (fun a => algebraMap K L (c a)))
    (I : Set K) (hI : MeasurableSet I) :
    let ν := Measure.map (normalizeHermitian Q c)
      ((Measure.pi fun _ : ι => μ).restrict (Q ⁻¹' I))
    MeasurePreserving A.mulVec ν ν := by
  have hm : Measurable (normalizeHermitian Q c) := by
    apply Measurable.of_eval
    intro i
    exact (hcmeas.comp hQmeas).mul (measurable_pi_apply i)
  have hnorm (x : ι → L) : Q (A *ᵥ x) = Q x :=
    (algebraMap K L).injective (by rw [hQ, hQ, hermitianNorm_mulVec J A hA])
  have ha := measurePreserving_hermitianMulVec μ J A hJ hA hstar
  exact Liu.FloorHaar.map_norm_shell_preserving _ ha hQmeas hI hnorm hm ha.measurable
    (fun x _ => normalizeHermitian_commutes J A hA Q c hQ x)

end Shell

section Fibre

variable {K L ι : Type*} [Field K] [NontriviallyNormedField L] [StarRing L] [Algebra K L]
  [Fintype ι]

/-- The fixed norm fibre of the original Hermitian space. -/
abbrev HermitianFibre (Q : (ι → L) → K) (β : K) := {x : ι → L // Q x = β}

/-- Normalize into the fibre itself. The value outside the norm shell never
contributes to the restricted ambient measure. -/
noncomputable def normalizeHermitianToFibre (J : Matrix ι ι L) (Q : (ι → L) → K)
    (c : K → K) (I : Set K) {β : K} (base : HermitianFibre Q β)
    (hQ : ∀ x, algebraMap K L (Q x) = hermitianNorm J x)
    (hfixed : ∀ a : K, star (algebraMap K L a) = algebraMap K L a)
    (hc : ∀ s ∈ I, c s ^ 2 * s = β) (x : ι → L) : HermitianFibre Q β := by
  classical
  exact if hx : Q x ∈ I then
    ⟨normalizeHermitian Q c x, normalizeHermitian_sets_norm J Q c hQ hfixed x β (hc _ hx)⟩
    else base

/-- The matrix isometry acts on the fixed norm fibre. -/
def hermitianFibreAction (J A : Matrix ι ι L) (hA : Aᴴ * J * A = J)
    (Q : (ι → L) → K) (hQ : ∀ x, algebraMap K L (Q x) = hermitianNorm J x)
    {β : K} (x : HermitianFibre Q β) : HermitianFibre Q β :=
  ⟨A *ᵥ x.val, ((algebraMap K L).injective (by
    rw [hQ, hQ, hermitianNorm_mulVec J A hA])).trans x.property⟩

variable [MeasurableSpace K] [MeasurableSpace L] [MeasurableMul₂ L]

theorem measurable_normalizeHermitianToFibre (J : Matrix ι ι L) (Q : (ι → L) → K)
    (c : K → K) (I : Set K) {β : K} (base : HermitianFibre Q β)
    (hQ : ∀ x, algebraMap K L (Q x) = hermitianNorm J x)
    (hfixed : ∀ a : K, star (algebraMap K L a) = algebraMap K L a)
    (hc : ∀ s ∈ I, c s ^ 2 * s = β)
    (hQmeas : Measurable Q) (hcmeas : Measurable (fun a => algebraMap K L (c a)))
    (hI : MeasurableSet I) :
    Measurable (normalizeHermitianToFibre J Q c I base hQ hfixed hc) := by
  classical
  unfold normalizeHermitianToFibre
  refine Measurable.dite (s := Q ⁻¹' I)
    (f := fun x => ⟨normalizeHermitian Q c x.val,
      normalizeHermitian_sets_norm J Q c hQ hfixed x.val β (hc _ x.property)⟩)
    (g := fun _ => base) ?_ measurable_const (hQmeas hI)
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  exact ((hcmeas.comp hQmeas).mul (measurable_pi_apply i)).comp measurable_subtype_coe

variable [BorelSpace L] [ProperSpace L] [MeasurableAdd₂ L] [DecidableEq ι]

/-- The canonical orbit measure is invariant on the fixed norm fibre itself. -/
theorem measurePreserving_normalizedHermitianFibre
    (μ : Measure L) [μ.IsAddHaarMeasure] [Regular μ] [SigmaFinite μ]
    (J A : Matrix ι ι L) (hJ : J.det ≠ 0) (hA : Aᴴ * J * A = J)
    (hstar : Continuous (star : L → L))
    (Q : (ι → L) → K) (c : K → K) (hQ : ∀ x, algebraMap K L (Q x) = hermitianNorm J x)
    (hfixed : ∀ a : K, star (algebraMap K L a) = algebraMap K L a)
    (I : Set K) (hI : MeasurableSet I) {β : K} (base : HermitianFibre Q β)
    (hc : ∀ s ∈ I, c s ^ 2 * s = β)
    (hQmeas : Measurable Q) (hcmeas : Measurable (fun a => algebraMap K L (c a))) :
    let ν := Measure.map (normalizeHermitianToFibre J Q c I base hQ hfixed hc)
      ((Measure.pi fun _ : ι => μ).restrict (Q ⁻¹' I))
    MeasurePreserving (hermitianFibreAction J A hA Q hQ) ν ν := by
  have ha := measurePreserving_hermitianMulVec μ J A hJ hA hstar
  have hnorm (x : ι → L) : Q (A *ᵥ x) = Q x :=
    (algebraMap K L).injective (by rw [hQ, hQ, hermitianNorm_mulVec J A hA])
  refine Liu.FloorHaar.map_norm_shell_preserving _ ha hQmeas hI hnorm
    (measurable_normalizeHermitianToFibre J Q c I base hQ hfixed hc hQmeas hcmeas hI)
    ((ha.measurable.comp measurable_subtype_coe).subtype_mk) ?_
  intro x hx
  have hx' : Q (A *ᵥ x) ∈ I := by rwa [hnorm]
  apply Subtype.ext
  simp only [normalizeHermitianToFibre, dite_eq_left hx, dite_eq_left hx']
  exact normalizeHermitian_commutes J A hA Q c hQ x

omit [BorelSpace L] [ProperSpace L] [MeasurableAdd₂ L] [DecidableEq ι] in
/-- Pushing forward the fibre measure gives the normalized ambient shell from
the matrix action theorem, which allows comparison on the ambient trace chart. -/
theorem map_normalizedHermitianFibre_ambient (μ : Measure (ι → L))
    (J : Matrix ι ι L) (Q : (ι → L) → K) (c : K → K)
    (hQ : ∀ x, algebraMap K L (Q x) = hermitianNorm J x)
    (hfixed : ∀ a : K, star (algebraMap K L a) = algebraMap K L a)
    (I : Set K) (hI : MeasurableSet I) {β : K} (base : HermitianFibre Q β)
    (hc : ∀ s ∈ I, c s ^ 2 * s = β)
    (hQmeas : Measurable Q) (hcmeas : Measurable (fun a => algebraMap K L (c a))) :
    Measure.map Subtype.val (Measure.map (normalizeHermitianToFibre J Q c I base hQ hfixed hc)
      (μ.restrict (Q ⁻¹' I))) = Measure.map (normalizeHermitian Q c) (μ.restrict (Q ⁻¹' I)) := by
  rw [Measure.map_map measurable_subtype_coe
    (measurable_normalizeHermitianToFibre J Q c I base hQ hfixed hc hQmeas hcmeas hI)]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (hQmeas hI)] with x hx
  have hx' : Q x ∈ I := hx
  simp only [Function.comp_apply, normalizeHermitianToFibre, dite_eq_left hx']

omit [DecidableEq ι] [MeasurableAdd₂ L] in
/-- At nonzero norm a marked linear-basis coordinate stays zero only if it was
zero before normalization. A single scalar Haar singleton suffices for the
null-set estimate. -/
theorem normalizedHermitianFibre_coordinate_null (μ : Measure L)
    [μ.IsAddHaarMeasure] [SigmaFinite μ]
    (J : Matrix ι ι L) (Q : (ι → L) → K) (c : K → K)
    (hQ : ∀ x, algebraMap K L (Q x) = hermitianNorm J x)
    (hfixed : ∀ a : K, star (algebraMap K L a) = algebraMap K L a)
    (I : Set K) (hI : MeasurableSet I) {β : K} (hβ : β ≠ 0) (base : HermitianFibre Q β)
    (hc : ∀ s ∈ I, c s ^ 2 * s = β)
    (hQmeas : Measurable Q) (hcmeas : Measurable (fun a => algebraMap K L (c a))) (i : ι) :
    Measure.map (normalizeHermitianToFibre J Q c I base hQ hfixed hc)
      ((Measure.pi fun _ : ι => μ).restrict (Q ⁻¹' I))
      {x | x.val i = 0} = 0 := by
  let bad : Set (ι → L) := Function.eval i ⁻¹' {(0 : L)}
  have hb : MeasurableSet bad := (measurable_pi_apply i) (measurableSet_singleton 0)
  have hn : Measure.pi (fun _ : ι => μ) bad = 0 :=
    Measure.pi_eval_preimage_null _ (measure_singleton (0 : L))
  have hN : Measurable (normalizeHermitian Q c) := by
    apply Measurable.of_eval
    intro j
    exact (hcmeas.comp hQmeas).mul (measurable_pi_apply j)
  have hbad : {x : HermitianFibre Q β | x.val i = 0} = Subtype.val ⁻¹' bad := rfl
  rw [hbad, ← Measure.map_apply measurable_subtype_coe hb,
    map_normalizedHermitianFibre_ambient _ J Q c hQ hfixed I hI base hc hQmeas hcmeas,
    Measure.map_apply hN hb, Measure.restrict_apply (hN hb)]
  apply measure_mono_null _ hn
  intro x hx
  have hcn : c (Q x) ≠ 0 := by
    intro hzero
    apply hβ
    simpa only [hzero, zero_pow (by decide : 2 ≠ 0), zero_mul] using (hc _ hx.2).symm
  have ha : algebraMap K L (c (Q x)) ≠ 0 := by
    intro hz
    exact hcn ((algebraMap K L).injective (hz.trans (map_zero _).symm))
  have hx' : algebraMap K L (c (Q x)) * x i = 0 := hx.1
  exact (mul_eq_zero.mp hx').resolve_left ha

end Fibre

#print axioms haarChar_eq_one_of_norm
#print axioms norm_eq_one_of_star_mul
#print axioms measurePreserving_hermitianMulVec
#print axioms hermitianNorm_base_smul
#print axioms normalizeHermitian_sets_norm
#print axioms measurePreserving_normalizedHermitianShell
#print axioms measurePreserving_normalizedHermitianFibre
#print axioms map_normalizedHermitianFibre_ambient
#print axioms normalizedHermitianFibre_coordinate_null

end Liu.NonsplitUnitary
