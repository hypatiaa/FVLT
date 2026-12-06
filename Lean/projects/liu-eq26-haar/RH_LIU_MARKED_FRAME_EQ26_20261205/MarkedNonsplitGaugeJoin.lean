import MarkedFrameNorm

/-! The invariant nonsplit shell measure and Liu's prescribed trace chart
are built from one shell on the original marked Gram matrix. -/

open Function Set Matrix MeasureTheory MeasureTheory.Measure
open scoped Matrix ENNReal

namespace Liu.Eq26TopFloor

open Liu.FloorHaar Liu.NonsplitTrace Liu.NonsplitUnitary

section Density

variable {K L : Type*} {n : ℕ} [Field K] [NontriviallyNormedField L] [Algebra K L]
  [StarRing L] [MeasurableSpace L]

/-- The literal fibre density parametrized by the live pivot, the orthogonal
coordinates, and the skew part. This expression uses the original measures
and is independent of the norm chosen to prove the local modulus equality. -/
noncomputable def markedTraceDensity (B : Matrix (Fin n) (Fin n) L) (τ : L)
    (μL : Measure L) (μβ : Measure (Algebra.trace K L).toAddMonoidHom.ker) (β : K) :
    Measure ((L × (Fin n → L)) × L) :=
  Measure.map (fun p : (L × (Fin n → L)) × (Algebra.trace K L).toAddMonoidHom.ker =>
    let t : L := unitOfLive p.1.1
    let b := (β - markedResidualNorm B p.1.2) / Algebra.norm K t
    (p.1, t * (algebraMap K L b * τ + (p.2 : L))))
    ((μL.prod (Measure.pi fun _ : Fin n => μL)).prod μβ)

end Density

variable {K L : Type*} {n : ℕ} [NontriviallyNormedField K] [NontriviallyNormedField L]
  [NormedAlgebra K L] [FiniteDimensional K L] [CompleteSpace K]
  [MeasurableSpace K] [MeasurableSpace L] [BorelSpace K] [BorelSpace L]
  [SecondCountableTopology K] [SecondCountableTopology L] [StarRing L] [ContinuousStar L]

local notation "V" => L × (Fin n → L)
local notation "A" => V × L
local notation "tr" => Algebra.trace K L

set_option linter.overlappingInstances false

omit [StarRing L] [ContinuousStar L] in
private theorem hvPivot : Measurable (fun z : L => (unitOfLive z : L)) := by
  classical
  let f : L → L := fun z => if z = 0 then 1 else z
  have hf : Measurable f := measurable_const.ite (measurableSet_singleton 0) measurable_id
  convert hf using 1
  funext z
  by_cases hz : z = 0 <;> simp [unitOfLive, f, hz]

omit [SecondCountableTopology K] [SecondCountableTopology L] in
private theorem measurable_fieldNorm [CharZero K]
    (ht : ∀ x : L, algebraMap K L (tr x) = x + star x)
    (hn : ∀ x : L, algebraMap K L (Algebra.norm K x) = star x * x) :
    Measurable (Algebra.norm K : L → K) := by
  have he (x : L) : Algebra.norm K x = tr (star x * x) / 2 := by
    apply (algebraMap K L).injective
    have htwo : (2 : L) ≠ 0 := by
      intro h
      exact (two_ne_zero : (2 : K) ≠ 0) ((algebraMap K L).injective
        (by simpa only [map_ofNat, map_zero] using h))
    rw [map_div₀, ht, hn, map_ofNat, star_mul, star_star, ← two_mul,
      mul_div_cancel_left₀ _ htwo]
  change Measurable (fun x : L => Algebra.norm K x)
  simp_rw [he]
  exact (((tr).continuous_of_finiteDimensional.measurable.comp
    ((continuous_star : Continuous (star : L → L)).mul continuous_id).measurable).div_const 2)

/-- The trace chart is on the actual marked coordinates with the actual
residual Gram norm. -/
noncomputable def fixedMarkedTraceChart [CharZero K]
    (B : Matrix (Fin n) (Fin n) L) (τ : L) (hτ : tr τ = 1)
    (ht : ∀ x : L, algebraMap K L (tr x) = x + star x)
    (hn : ∀ x : L, algebraMap K L (Algebra.norm K x) = star x * x) :
    A ≃ᵐ (V × (tr).toAddMonoidHom.ker) × K := by
  let hsec := scalarTraceSection_rightInverse tr τ hτ
  have hτc : Continuous (scalarTraceSection (K := K) τ) :=
    (continuous_algebraMap K L).mul continuous_const
  exact traceCoordinates (tr).toAddMonoidHom (scalarTraceSection τ) hsec
    (fun x : V => unitOfLive x.1) (qPivotUnit (K := K)) (fun x : V => markedResidualNorm B x.2)
    (hvPivot.comp measurable_fst) ((measurable_fieldNorm ht hn).comp (hvPivot.comp measurable_fst))
    ((continuous_markedResidualNorm B).measurable.comp measurable_snd)
    ((continuous_traceSplit _ _ hsec (tr).continuous_of_finiteDimensional hτc).measurable)
    ((continuous_traceSplit_symm _ _ hsec hτc).measurable)

theorem traceGauge_fixedMarkedTraceChart [CharZero K]
    (B : Matrix (Fin n) (Fin n) L) (τ : L) (hτ : tr τ = 1)
    (ht : ∀ x : L, algebraMap K L (tr x) = x + star x)
    (hn : ∀ x : L, algebraMap K L (Algebra.norm K x) = star x * x)
    (μL : Measure L) (μβ : Measure (tr).toAddMonoidHom.ker) (β : K) :
    traceGauge (fixedMarkedTraceChart B τ hτ ht hn)
      ((μL.prod (Measure.pi fun _ : Fin n => μL)).prod μβ) β = markedTraceDensity B τ μL μβ β := rfl

variable [CharZero K] [LocallyCompactSpace K] [LocallyCompactSpace L] [ProperSpace L]
  [IsUltrametricDist K] [MeasurableSpace (Matrix (Fin (n+2)) (Fin (n+2)) L)ˣ]

/-- Obtain `hlocal` for the nonsplit branch with Liu's literal trace gauge.
The shell and scalar appear only as witnesses inside the proof. -/
theorem nonsplit_markedFrame_unitPivot
    (B : Matrix (Fin n) (Fin n) L) (hB : Bᴴ = B) (hdet : (markedFrameGram B).det ≠ 0)
    (N : ℕ) (hN : N ≠ 0) (z : Fin (n+2) → L)
    (O : OrbitSection (topMarkedStabilizer (markedFrameGram B) z) (topNormFibre (markedFrameGram B) N))
    (hO : ∀ g, (O.orbit g).val = (↑g.val⁻¹ : Matrix (Fin (n+2)) (Fin (n+2)) L) *ᵥ z)
    (hfix : ∀ r : K, star (algebraMap K L r) = algebraMap K L r)
    (ht : ∀ x : L, algebraMap K L (tr x) = x + star x)
    (hn : ∀ x : L, algebraMap K L (Algebra.norm K x) = star x * x)
    (hd : Module.finrank K L = 2) (τ : L) (hτ : tr τ = 1)
    (μK : Measure K) [μK.IsAddHaarMeasure] [Regular μK] [SigmaFinite μK]
    (μL : Measure L) [μL.IsAddHaarMeasure] [Regular μL] [SigmaFinite μL]
    (μβ : Measure (tr).toAddMonoidHom.ker) [SFinite μβ]
    (htrace : MeasurePreserving (traceSplit (tr).toAddMonoidHom (scalarTraceSection τ)
      (scalarTraceSection_rightInverse tr τ hτ)) μL (μK.prod μβ))
    (hmod : ∀ r : Lˣ, distribHaarChar L r = distribHaarChar K (unitFieldNorm (K := K) r)) :
    let G := markedFrameGram B
    let p := topPivotGood G N (Fin.succ 0)
    MeasurableSet p ∧ ∃ ν : Measure (topNormFibre G N), SigmaFinite ν ∧
      Measure.map (markedAmbientCoordinates 0 0 ∘ Subtype.val) ν =
        traceGauge (fixedMarkedTraceChart B τ hτ ht hn)
          ((μL.prod (Measure.pi fun _ : Fin n => μL)).prod μβ) (-(N : K)) ∧
      ν pᶜ = 0 ∧ ∀ g, MeasurePreserving (orbitRight O g) ν ν := by
  let G := markedFrameGram B
  let Q := markedFrameValue (K := K) B
  let QA := markedQuadricNorm tr (markedResidualNorm B)
  let e : (Fin (n+2) → L) ≃ᵐ A := markedAmbientCoordinates 0 0
  have hQa : Measurable QA := measurable_markedQuadricNorm B
  have hQm : Measurable Q := hQa.comp e.measurable
  have hIso : Isometry (algebraMap K L) := by
    apply Isometry.of_dist_eq
    intro a b
    rw [dist_eq_norm, dist_eq_norm, ← (algebraMap K L).map_sub, norm_algebraMap']
  obtain ⟨hg,ν,hσ,⟨S,c,_,hSo,_,h0,hfin,hc,hscale,hm⟩,hnull,hinv⟩ :=
    nonsplitPlace_unitPivot μK μL G hdet continuous_star Q (markedFrameValue_map B hB ht)
      hQm hIso hfix N hN z (Fin.succ 0) O hO
  have hbscale (r : K) (x : Fin n → L) :
      markedResidualNorm B (fun j => algebraMap K L r * x j) = r^2 * markedResidualNorm B x := by
    apply (algebraMap K L).injective
    rw [map_mul, markedResidualNorm_map B hB ht, markedResidualNorm_map B hB ht]
    exact hermitianNorm_base_smul B hfix r x
  have hτc : Continuous (scalarTraceSection (K := K) τ) :=
    (continuous_algebraMap K L).mul continuous_const
  let hsec := scalarTraceSection_rightInverse tr τ hτ
  let γ := traceGauge (fixedMarkedTraceChart B τ hτ ht hn)
    ((μL.prod (Measure.pi fun _ : Fin n => μL)).prod μβ) (-(N : K))
  have hγ : γ = (μK S)⁻¹ • Measure.map (fun y : A => scaleMarked (algebraMap K L (c (QA y))) y)
      (((μL.prod (Measure.pi fun _ : Fin n => μL)).prod μL).restrict (QA ⁻¹' S)) := by
    exact (markedNonsplit_traceGauge tr τ hτ (markedResidualNorm B) hd hn hbscale hQa
      (hvPivot.comp measurable_fst) ((measurable_fieldNorm ht hn).comp (hvPivot.comp measurable_fst))
      ((continuous_markedResidualNorm B).measurable.comp measurable_snd)
      ((continuous_traceSplit _ _ hsec (tr).continuous_of_finiteDimensional hτc).measurable)
      ((continuous_traceSplit_symm _ _ hsec hτc).measurable)
      μL μK μβ htrace hmod (-(N : K)) S hSo.measurableSet h0 hfin c hc hscale).1
  have hMB : Measurable (normalizeHermitian Q c) := by
    exact measurable_pi_iff.mpr fun i =>
      ((continuous_algebraMap K L).measurable.comp (hc.comp hQm)).mul (measurable_pi_apply i)
  have hMA : Measurable (fun y : A => scaleMarked (algebraMap K L (c (QA y))) y) := by
    have h := (continuous_algebraMap K L).measurable.comp (hc.comp hQa)
    exact ((h.mul (measurable_fst.comp measurable_fst)).prodMk
      (measurable_pi_iff.mpr fun i => h.mul ((measurable_pi_apply i).comp
        (measurable_snd.comp measurable_fst)))).prodMk (h.mul measurable_snd)
  refine ⟨hg,ν,hσ,?_,hnull,hinv⟩
  exact orbitGauge_matchesTraceGauge ν Subtype.val measurable_subtype_coe e _ _ γ
    (markedAmbientCoordinates_preserving μL 0 0) Q QA S (hQa hSo.measurableSet)
    (fun _ => rfl) _ _ hMB hMA (fun _ => rfl) _ hm hγ

#print axioms fixedMarkedTraceChart
#print axioms nonsplit_markedFrame_unitPivot

end Liu.Eq26TopFloor
