import SplitWeightedHaar

/-! The integral trace-one coordinates and additive Haar normalization of Liu §10.2. -/

open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace Liu.FloorHaar

section Trace

variable {K L : Type*} [AddCommGroup K] [AddCommGroup L]

/-- A section of trace separates the trace coordinate and the skew coordinate. -/
def traceSplit (tr : L →+ K) (sectionOfTrace : K →+ L)
    (hsection : ∀ b, tr (sectionOfTrace b) = b) : L ≃+ K × tr.ker where
  toFun c := (tr c, ⟨c - sectionOfTrace (tr c), by
    change tr (c - sectionOfTrace (tr c)) = 0
    rw [map_sub, hsection, sub_self]⟩)
  invFun q := sectionOfTrace q.1 + q.2
  left_inv c := by
    change sectionOfTrace (tr c) + (c - sectionOfTrace (tr c)) = c
    abel
  right_inv q := by
    have hq : tr (q.2 : L) = 0 := q.2.property
    have hb : tr (sectionOfTrace q.1 + q.2) = q.1 := by
      rw [map_add, hsection, hq, add_zero]
    apply Prod.ext
    · exact hb
    · apply Subtype.ext
      change sectionOfTrace q.1 + (q.2 : L) - sectionOfTrace
        (tr (sectionOfTrace q.1 + q.2)) = q.2
      rw [hb]
      abel
  map_add' c d := by
    apply Prod.ext
    · exact map_add tr c d
    · apply Subtype.ext
      change c + d - sectionOfTrace (tr (c + d)) =
        c - sectionOfTrace (tr c) + (d - sectionOfTrace (tr d))
      rw [map_add tr, map_add sectionOfTrace]
      abel

/-- The trace kernel is the skew space when the embedded trace is the conjugate sum. -/
theorem trace_zero_iff_skew (tr : L →+ K) (base : K →+ L)
    (hbase : Function.Injective base) (bar : L → L)
    (htrace : ∀ c, base (tr c) = c + bar c) (c : L) :
    tr c = 0 ↔ bar c = -c := by
  rw [← hbase.eq_iff, map_zero, htrace, add_comm, add_eq_zero_iff_eq_neg]

/-- Trace and the section are integral maps, so the integral lattice splits as the product
of the fixed integer lattice and the integral part of the skew space. -/
theorem traceSplit_preimage_box (tr : L →+ K) (sectionOfTrace : K →+ L)
    (hsection : ∀ b, tr (sectionOfTrace b) = b) (OK : AddSubgroup K) (OL : AddSubgroup L)
    (htr : ∀ c ∈ OL, tr c ∈ OK) (hτ : ∀ b ∈ OK, sectionOfTrace b ∈ OL) :
    traceSplit tr sectionOfTrace hsection ⁻¹'
      ((OK : Set K) ×ˢ ((fun β : tr.ker => (β : L)) ⁻¹' (OL : Set L))) =
        (OL : Set L) := by
  ext c
  change (tr c ∈ OK ∧ c - sectionOfTrace (tr c) ∈ OL) ↔ c ∈ OL
  constructor
  · rintro ⟨hb, hβ⟩
    simpa only [sub_add_cancel] using OL.add_mem hβ (hτ _ hb)
  · intro hc
    exact ⟨htr c hc, OL.sub_mem hc (hτ _ (htr c hc))⟩

variable [TopologicalSpace K] [TopologicalSpace L] [IsTopologicalAddGroup L]

theorem continuous_traceSplit (tr : L →+ K) (sectionOfTrace : K →+ L)
    (hsection : ∀ b, tr (sectionOfTrace b) = b)
    (htr : Continuous tr) (hτ : Continuous sectionOfTrace) :
    Continuous (traceSplit tr sectionOfTrace hsection) :=
  htr.prodMk ((continuous_id.sub (hτ.comp htr)).subtype_mk _)

theorem continuous_traceSplit_symm (tr : L →+ K) (sectionOfTrace : K →+ L)
    (hsection : ∀ b, tr (sectionOfTrace b) = b) (hτ : Continuous sectionOfTrace) :
    Continuous (traceSplit tr sectionOfTrace hsection).symm :=
  (hτ.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)

variable [MeasurableSpace K] [MeasurableSpace L] [BorelSpace K] [BorelSpace L]
  [SecondCountableTopology K] [LocallyCompactSpace K] [IsTopologicalAddGroup K]

/-- With Liu's mass-one integer-lattice normalization, the trace splitting has exactly
unit Jacobian. The Borel Haar measure of the skew space is normalized on its own
integer lattice. -/
theorem traceSplit_measurePreserving (tr : L →+ K) (sectionOfTrace : K →+ L)
    (hsection : ∀ b, tr (sectionOfTrace b) = b)
    (htr : Continuous tr) (hτ : Continuous sectionOfTrace)
    [BorelSpace tr.ker] [LocallyCompactSpace tr.ker] [SecondCountableTopology tr.ker]
    (μL : Measure L) (μK : Measure K) (μβ : Measure tr.ker)
    [μL.IsAddHaarMeasure] [μK.IsAddHaarMeasure] [μβ.IsAddHaarMeasure]
    [SigmaFinite μK] [SigmaFinite μβ]
    (OK : AddSubgroup K) (OL : AddSubgroup L)
    (hOK : MeasurableSet (OK : Set K)) (hOL : MeasurableSet (OL : Set L))
    (htri : ∀ c ∈ OL, tr c ∈ OK) (hτi : ∀ b ∈ OK, sectionOfTrace b ∈ OL)
    (hLmass : μL (OL : Set L) = 1) (hKmass : μK (OK : Set K) = 1)
    (hβmass : μβ ((fun β : tr.ker => (β : L)) ⁻¹' (OL : Set L)) = 1) :
    MeasurePreserving (traceSplit tr sectionOfTrace hsection) μL (μK.prod μβ) := by
  let e := traceSplit tr sectionOfTrace hsection
  have hc : Continuous e := continuous_traceSplit tr sectionOfTrace hsection htr hτ
  have hc' : Continuous e.symm := continuous_traceSplit_symm tr sectionOfTrace hsection hτ
  have : IsAddHaarMeasure (Measure.map e μL) := e.isAddHaarMeasure_map μL hc hc'
  have hm := isAddLeftInvariant_eq_smul (Measure.map e μL) (μK.prod μβ)
  let B : Set (K × tr.ker) := (OK : Set K) ×ˢ ((fun β : tr.ker => (β : L)) ⁻¹' OL)
  have hB : MeasurableSet B := hOK.prod (continuous_subtype_val.measurable hOL)
  have hpre : e ⁻¹' B = (OL : Set L) :=
    traceSplit_preimage_box tr sectionOfTrace hsection OK OL htri hτi
  have hBmass : (μK.prod μβ) B = 1 := by
    simp [B, Measure.prod_prod, hKmass, hβmass]
  have hscale : (addHaarScalarFactor (Measure.map e μL) (μK.prod μβ) : ℝ≥0∞) = 1 := by
    have hb := congrArg (fun μ : Measure (K × tr.ker) => μ B) hm
    rw [Measure.map_apply hc.measurable hB, hpre, hLmass, Measure.smul_apply, hBmass] at hb
    change 1 = (addHaarScalarFactor (Measure.map e μL) (μK.prod μβ) : ℝ≥0∞) * 1 at hb
    simpa only [mul_one] using hb.symm
  refine ⟨hc.measurable, ?_⟩
  rw [hm]
  change ((addHaarScalarFactor (Measure.map e μL) (μK.prod μβ) : ℝ≥0∞) •
    (μK.prod μβ)) = μK.prod μβ
  rw [hscale, one_smul]

end Trace

section Scalar

variable {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]

/-- A trace-one scalar realizes the additive section as multiplication by τ. -/
def scalarTraceSection (τ : L) : K →+ L where
  toFun b := (algebraMap K L) b * τ
  map_zero' := by simp
  map_add' b c := by simp [add_mul]

theorem scalarTraceSection_rightInverse (tr : L →ₗ[K] K) (τ : L) (hτ : tr τ = 1)
    (b : K) : tr (scalarTraceSection (K := K) τ b) = b := by
  change tr (algebraMap K L b * τ) = b
  rw [← Algebra.smul_def, map_smul, hτ, smul_eq_mul, mul_one]

end Scalar

section Split

variable {K : Type*} [AddCommGroup K]

/-- In the split algebra, τ = (1,0) and c = (x,y) has trace x+y and skew part
(-y,y). The two chart coordinates are x+y and y. -/
def splitPair : K × K ≃+ K × K where
  toFun p := (p.1 + p.2, p.2)
  invFun p := (p.1 - p.2, p.2)
  left_inv p := Prod.ext (add_sub_cancel_right p.1 p.2) rfl
  right_inv p := Prod.ext (sub_add_cancel p.1 p.2) rfl
  map_add' p q := Prod.ext (by
    change p.1 + q.1 + (p.2 + q.2) = (p.1 + p.2) + (q.1 + q.2)
    abel) rfl

theorem splitPair_reconstruct (c : K × K) :
    ((splitPair c).1, (0 : K)) + (-(splitPair c).2, (splitPair c).2) = c := by
  apply Prod.ext
  · change c.1 + c.2 + -c.2 = c.1
    simp
  · exact zero_add _

variable [MeasurableSpace K] [MeasurableAdd₂ K]

/-- The concrete split coordinate map is an additive shear, preserving the two
original Haar factors. Its inverse and the construction use no division by 2. -/
theorem splitPair_measurePreserving (μ ν : Measure K) [SFinite μ] [SFinite ν]
    [μ.IsAddRightInvariant] :
    MeasurePreserving (splitPair (K := K)) (μ.prod ν) (μ.prod ν) :=
  measurePreserving_add_prod μ ν

end Split

section Pivot

variable {K : Type*} [NontriviallyNormedField K]

/-- For t = (t₁,t₂), write s = tc, split c into trace and skew coordinates,
and use the norm value as the first coordinate. The residual norm r is fixed. -/
def splitPivot (t₁ t₂ : Kˣ) (r : K) (s : K × K) : K × K :=
  let c := ((↑t₁⁻¹ : K) * s.1, (↑t₂⁻¹ : K) * s.2)
  ((↑(t₁ * t₂) : K) * (splitPair c).1 + r, (splitPair c).2)

/-- The trace coefficient t₁t₂ is t·bar t in the fixed copy of K. -/
theorem splitPivot_norm (t₁ t₂ : Kˣ) (r : K) (s : K × K) :
    (splitPivot t₁ t₂ r s).1 = (t₁ : K) * s.2 + (t₂ : K) * s.1 + r := by
  change (↑(t₁ * t₂) : K) * ((↑t₁⁻¹ : K) * s.1 + (↑t₂⁻¹ : K) * s.2) + r = _
  rw [Units.val_mul, mul_add]
  have ht₁ : (t₁ : K) * (↑t₁⁻¹ : K) = 1 := by
    exact congrArg Units.val (mul_inv_cancel t₁)
  have ht₂ : (t₂ : K) * (↑t₂⁻¹ : K) = 1 := by
    exact congrArg Units.val (mul_inv_cancel t₂)
  calc
    _ = ((t₂ : K) * ((t₁ : K) * (↑t₁⁻¹ : K)) * s.1) +
        ((t₁ : K) * ((t₂ : K) * (↑t₂⁻¹ : K)) * s.2) + r := by ring
    _ = _ := by rw [ht₁, ht₂, mul_one, mul_one, add_comm ((t₂ : K) * s.1)]

variable [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

/-- The product modulus of s ↦ c = t⁻¹s cancels the inverse modulus from the
coefficient t₁t₂ in the trace output. This is equality of the full pushforward
measure in the norm and skew coordinates. -/
theorem splitPivot_measurePreserving (μ ν : Measure K)
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    [SFinite μ] [SFinite ν] (t₁ t₂ : Kˣ) (r : K) :
    MeasurePreserving (splitPivot t₁ t₂ r) (μ.prod ν) (μ.prod ν) := by
  let f₁ (x : K) := (↑t₁⁻¹ : K) * x
  let f₂ (x : K) := (↑t₂⁻¹ : K) * x
  let g₁ (x : K) := (↑(t₁ * t₂) : K) * x + r
  let f := Prod.map f₁ f₂
  let e := splitPair (K := K)
  let g := Prod.map g₁ (id : K → K)
  have hf₁ : Measurable f₁ := by unfold f₁; fun_prop
  have hf₂ : Measurable f₂ := by unfold f₂; fun_prop
  have hg₁ : Measurable g₁ := by unfold g₁; fun_prop
  have hf : Measurable f := hf₁.prodMap hf₂
  have he := splitPair_measurePreserving μ ν
  have hg : Measurable g := hg₁.prodMap measurable_id
  have hmapf : Measure.map f (μ.prod ν) =
      (distribHaarChar K (t₁ * t₂) : ℝ≥0∞) • (μ.prod ν) := by
    have h₁ : Measure.map f₁ μ = distribHaarChar K t₁ • μ := by
      simpa only [f₁, add_zero, inv_inv] using
        Liu.WeightedHaar.map_affine_haar μ t₁⁻¹ 0
    have h₂ : Measure.map f₂ ν = distribHaarChar K t₂ • ν := by
      simpa only [f₂, add_zero, inv_inv] using
        Liu.WeightedHaar.map_affine_haar ν t₂⁻¹ 0
    rw [show f = Prod.map f₁ f₂ from rfl, ← Measure.map_prod_map μ ν hf₁ hf₂, h₁, h₂,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← map_mul]
    rfl
  have hmapg : Measure.map g (μ.prod ν) =
      (distribHaarChar K (t₁ * t₂)⁻¹ : ℝ≥0∞) • (μ.prod ν) := by
    rw [show g = Prod.map g₁ id from rfl, ← Measure.map_prod_map μ ν hg₁ measurable_id,
      Measure.map_id, show Measure.map g₁ μ = distribHaarChar K (t₁ * t₂)⁻¹ • μ from
        Liu.WeightedHaar.map_affine_haar μ (t₁ * t₂) r, Measure.prod_smul_left]
    rfl
  have hcancel :
      (distribHaarChar K (t₁ * t₂) : ℝ≥0∞) *
        (distribHaarChar K (t₁ * t₂)⁻¹ : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_mul, ← map_mul, mul_inv_cancel, map_one, ENNReal.coe_one]
  change MeasurePreserving (g ∘ (e ∘ f)) (μ.prod ν) (μ.prod ν)
  refine ⟨hg.comp (he.measurable.comp hf), ?_⟩
  rw [← Measure.map_map hg (he.measurable.comp hf), ← Measure.map_map he.measurable hf,
    hmapf, Measure.map_smul _ he.measurable.aemeasurable, he.map_eq,
    Measure.map_smul _ hg.aemeasurable, hmapg, smul_smul, hcancel, one_smul]

end Pivot

#print axioms trace_zero_iff_skew
#print axioms traceSplit_preimage_box
#print axioms traceSplit_measurePreserving
#print axioms scalarTraceSection_rightInverse
#print axioms splitPair_reconstruct
#print axioms splitPair_measurePreserving
#print axioms splitPivot_norm
#print axioms splitPivot_measurePreserving

end Liu.FloorHaar
