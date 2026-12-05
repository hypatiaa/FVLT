import MarkedNonsplitAssembly
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Quadratic trace and the integral trace/skew basis in Liu §10.2.
The arithmetic local input is a unit moved by the residual involution. -/

open Function Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace Liu.FixedCompletion

open Liu.FloorHaar

section TraceIdentity

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

private theorem quadratic_aut_univ [DecidableEq (L ≃ₐ[K] L)] (c : L ≃ₐ[K] L) (hc : c ≠ 1)
    (hdeg : Module.finrank K L = 2) :
    (Finset.univ : Finset (L ≃ₐ[K] L)) = {1, c} := by
  have hcard : Fintype.card (L ≃ₐ[K] L) = 2 := by
    simpa only [Nat.card_eq_fintype_card] using (IsGalois.card_aut_eq_finrank K L).trans hdeg
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ, hcard]
  simp [Ne.symm hc]

/-- With the two relative automorphisms identified, the local trace is the
actual conjugate sum. -/
theorem quadratic_trace_eq_sum (c : L ≃ₐ[K] L) (hc : c ≠ 1)
    (hdeg : Module.finrank K L = 2) (x : L) :
    algebraMap K L (Algebra.trace K L x) = x + c x := by
  classical
  rw [trace_eq_sum_automorphisms, quadratic_aut_univ c hc hdeg]
  simp [Ne.symm hc]

/-- The actual quadratic norm is the product with the other conjugate. -/
theorem quadratic_norm_eq_product (c : L ≃ₐ[K] L) (hc : c ≠ 1)
    (hdeg : Module.finrank K L = 2) (x : L) :
    algebraMap K L (Algebra.norm K x) = x * c x := by
  classical
  rw [Algebra.norm_eq_prod_automorphisms, quadratic_aut_univ c hc hdeg]
  simp [Ne.symm hc]

end TraceIdentity

section IntegralBasis

variable {K L : Type*} [NontriviallyNormedField K] [NontriviallyNormedField L]
  [NormedAlgebra K L] [IsUltrametricDist L]

/-- If conjugation is isometric, the trace sends the actual integer ball to the
fixed-field integer ball. -/
theorem trace_norm_le (c : L ≃ₐ[K] L) (hc : ∀ z, ‖c z‖ = ‖z‖)
    (htr : ∀ z, algebraMap K L (Algebra.trace K L z) = z + c z) (x : L) :
    ‖Algebra.trace K L x‖ ≤ ‖x‖ := by
  calc
    ‖Algebra.trace K L x‖ = ‖algebraMap K L (Algebra.trace K L x)‖ := (norm_algebraMap' L _).symm
    _ ≤ ‖x‖ := by
      rw [htr]
      simpa only [hc, max_self] using IsUltrametricDist.norm_add_le_max x (c x)

/-- A residue element moved by conjugation gives a unit of the skew line. A
trace-one integer is obtained by dividing a unit-trace integer by its trace.
The second branch works when two has positive valuation. -/
theorem exists_traceOne_and_skewUnit
    (c : L ≃ₐ[K] L) (hc : ∀ z, ‖c z‖ = ‖z‖) (hc2 : ∀ z, c (c z) = z)
    (htr : ∀ z, algebraMap K L (Algebra.trace K L z) = z + c z)
    (a : L) (ha : ‖a‖ ≤ 1) (hmove : ‖a - c a‖ = 1) :
    ∃ τ κ : L, ‖τ‖ ≤ 1 ∧ Algebra.trace K L τ = 1 ∧
      ‖κ‖ = 1 ∧ Algebra.trace K L κ = 0 := by
  have hTwo : ‖(2 : L)‖ ≤ 1 := by
    simpa only [one_add_one_eq_two, norm_one, max_self] using
      IsUltrametricDist.norm_add_le_max (1 : L) 1
  have htrace1 : Algebra.trace K L (1 : L) = 2 := by
    apply (algebraMap K L).injective
    rw [htr]
    simp only [map_one, one_add_one_eq_two, map_ofNat]
  obtain ⟨w, hw, hwt⟩ : ∃ w : L, ‖w‖ ≤ 1 ∧ ‖Algebra.trace K L w‖ = 1 := by
    rcases eq_or_lt_of_le hTwo with h | h
    · refine ⟨1, by simp, ?_⟩
      rw [htrace1, ← norm_algebraMap' L, map_ofNat, h]
    · refine ⟨a, ha, ?_⟩
      rw [← norm_algebraMap' L, htr, show a + c a = (a - c a) + 2 * c a by ring]
      have hb : ‖2 * c a‖ < 1 := by
        rw [norm_mul, hc]
        exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left ha (norm_nonneg (2 : L))) h
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hmove]; exact ne_of_gt hb),
        hmove, max_eq_left hb.le]
  let t := Algebra.trace K L w
  have ht : ‖t‖ = 1 := hwt
  have ht0 : t ≠ 0 := norm_pos_iff.mp (by rw [ht]; exact zero_lt_one)
  refine ⟨t⁻¹ • w, a - c a, ?_, ?_, hmove, ?_⟩
  · rw [norm_smul, norm_inv, ht, inv_one, one_mul]
    exact hw
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ ht0]
  · apply (algebraMap K L).injective
    rw [htr, map_zero, map_sub, hc2]
    abel

variable [FiniteDimensional K L]

/-- The trace-one vector and unit skew vector give a linear equivalence in
degree two. Injectivity follows by taking the trace first. -/
noncomputable def traceSkewBasis (τ κ : L) (hτ : Algebra.trace K L τ = 1)
    (hκ : Algebra.trace K L κ = 0) (hκ0 : κ ≠ 0)
    (hdeg : Module.finrank K L = 2) : (K × K) ≃ₗ[K] L := by
  let f := (LinearMap.fst K K K).smulRight τ + (LinearMap.snd K K K).smulRight κ
  have hdim : Module.finrank K (K × K) = Module.finrank K L := by simp [hdeg]
  have hi : Injective f := by
    intro p q h
    change p.1 • τ + p.2 • κ = q.1 • τ + q.2 • κ at h
    have htr := congrArg (Algebra.trace K L) h
    have hfst : p.1 = q.1 := by simpa [map_add, map_smul, hτ, hκ] using htr
    rw [hfst] at h
    have h' := add_left_cancel h
    rw [Algebra.smul_def, Algebra.smul_def] at h'
    exact Prod.ext hfst ((algebraMap K L).injective (mul_right_cancel₀ hκ0 h'))
  exact LinearEquiv.ofBijective f ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩

omit [IsUltrametricDist L] in
theorem traceSkewBasis_apply (τ κ : L) (hτ : Algebra.trace K L τ = 1)
    (hκ : Algebra.trace K L κ = 0) (hκ0 : κ ≠ 0)
    (hdeg : Module.finrank K L = 2) (p : K × K) :
    traceSkewBasis τ κ hτ hκ hκ0 hdeg p = p.1 • τ + p.2 • κ := rfl

/-- The basis identifies the actual integer ball with the product of its
two fixed-field integer coordinate balls. -/
theorem traceSkewBasis_integer_iff (τ κ : L)
    (hτ : Algebra.trace K L τ = 1) (hτn : ‖τ‖ ≤ 1)
    (hκ : Algebra.trace K L κ = 0) (hκn : ‖κ‖ = 1)
    (hκ0 : κ ≠ 0) (hdeg : Module.finrank K L = 2)
    (htr : ∀ x : L, ‖Algebra.trace K L x‖ ≤ ‖x‖) (p : K × K) :
    ‖traceSkewBasis τ κ hτ hκ hκ0 hdeg p‖ ≤ 1 ↔ ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 := by
  rw [traceSkewBasis_apply]
  have hTr : Algebra.trace K L (p.1 • τ + p.2 • κ) = p.1 := by
    simp [map_add, map_smul, hτ, hκ]
  have hsm : ‖p.2 • κ‖ = ‖p.2‖ := by rw [norm_smul, hκn, mul_one]
  constructor
  · intro h
    have h1 : ‖p.1‖ ≤ 1 := hTr ▸ (htr (p.1 • τ + p.2 • κ)).trans h
    refine ⟨h1, ?_⟩
    have h1' : ‖p.1 • τ‖ ≤ 1 := by
      rw [norm_smul]
      simpa using mul_le_mul h1 hτn (norm_nonneg τ) (zero_le_one : (0 : ℝ) ≤ 1)
    have hh := IsUltrametricDist.norm_add_le_max (p.1 • τ + p.2 • κ) (-(p.1 • τ))
    rw [show p.1 • τ + p.2 • κ + -(p.1 • τ) = p.2 • κ by abel, hsm, norm_neg] at hh
    exact hh.trans (max_le h h1')
  · rintro ⟨h1,h2⟩
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      (by
        rw [norm_smul]
        simpa using mul_le_mul h1 hτn (norm_nonneg τ) (zero_le_one : (0 : ℝ) ≤ 1))
      (hsm ▸ h2))

end IntegralBasis

section Haar

variable {K L : Type*} [NontriviallyNormedField K] [NontriviallyNormedField L]
  [NormedAlgebra K L] [FiniteDimensional K L] [CompleteSpace K]
  [IsUltrametricDist L] [LocallyCompactSpace L]
  [SecondCountableTopology K] [SecondCountableTopology L]
  [MeasurableSpace K] [MeasurableSpace L] [BorelSpace K] [BorelSpace L]

set_option linter.overlappingInstances false in
/-- The trace/skew basis carries the original Haar normalization exactly. The
two measures agree by uniqueness and their mass-one integer boxes. -/
theorem traceSkewBasis_measurePreserving (τ κ : L)
    (hτ : Algebra.trace K L τ = 1) (hτn : ‖τ‖ ≤ 1)
    (hκ : Algebra.trace K L κ = 0) (hκn : ‖κ‖ = 1)
    (hκ0 : κ ≠ 0) (hdeg : Module.finrank K L = 2)
    (htr : ∀ x : L, ‖Algebra.trace K L x‖ ≤ ‖x‖)
    (μK : Measure K) [μK.IsAddHaarMeasure] [SigmaFinite μK]
    (μL : Measure L) [μL.IsAddHaarMeasure]
    (hK : μK (Metric.closedBall (0 : K) 1) = 1)
    (hL : μL (Metric.closedBall (0 : L) 1) = 1) :
    MeasurePreserving (traceSkewBasis τ κ hτ hκ hκ0 hdeg) (μK.prod μK) μL := by
  let e := (traceSkewBasis τ κ hτ hκ hκ0 hdeg).toContinuousLinearEquiv
  let P := μK.prod μK
  have hme : Measurable e := e.continuous.measurable
  have : IsAddHaarMeasure (Measure.map e P) :=
    e.toLinearEquiv.toAddEquiv.isAddHaarMeasure_map P e.continuous e.symm.continuous
  have heq := isAddLeftInvariant_eq_smul (Measure.map e P) μL
  let BL := Metric.closedBall (0 : L) 1
  let BK := Metric.closedBall (0 : K) 1
  have hpre : e ⁻¹' BL = BK ×ˢ BK := by
    ext x
    simp only [mem_preimage, BL, BK, Metric.mem_closedBall, dist_zero_right, mem_prod]
    exact traceSkewBasis_integer_iff τ κ hτ hτn hκ hκn hκ0 hdeg htr x
  have hmass := congrArg (fun m : Measure L => m BL) heq
  change _ = _ at hmass
  rw [Measure.map_apply hme Metric.isClosed_closedBall.measurableSet, hpre, Measure.prod_prod,
    show μK BK = 1 from hK, mul_one, Measure.smul_apply, show μL BL = 1 from hL] at hmass
  have hunit : addHaarScalarFactor (Measure.map e P) μL = 1 := by
    apply ENNReal.coe_injective
    simpa using hmass.symm
  refine ⟨hme, ?_⟩
  change Measure.map e P = μL
  rw [heq, hunit, one_smul]

end Haar

#print axioms quadratic_trace_eq_sum
#print axioms quadratic_norm_eq_product
#print axioms exists_traceOne_and_skewUnit
#print axioms traceSkewBasis_integer_iff
#print axioms traceSkewBasis_measurePreserving

end Liu.FixedCompletion
