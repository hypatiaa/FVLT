import MarkedNonsplitGauge

/-! Join the nonsplit marked trace gauge, shell construction, and invariance.
The trace chart is compared to the genuine norm only on its live-pivot domain. -/

open Function Filter Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace Liu.NonsplitTrace

open Liu.FloorHaar

variable {K L J : Type*}
  [NontriviallyNormedField K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K]
  [NontriviallyNormedField L] [LocallyCompactSpace L] [MeasurableSpace L] [BorelSpace L]
  [SecondCountableTopology L] [ProperSpace L] [NormedAlgebra K L] [FiniteDimensional K L]
  [StarRing L] [Fintype J]

local notation "V" => L × (J → L)
local notation "A" => V × L

/-- Scalar multiplication on Liu's hyperbolic and orthogonal blocks. -/
def scaleMarked (r : L) (z : A) : A := ((r * z.1.1, fun j => r * z.1.2 j), r * z.2)

set_option linter.overlappingInstances false in
/-- The genuine local nonsplit marked trace gauge is invariant and its marked
exception is null. The normalization is constructed from the fixed field
and the trace chart here, and required to preserve no measure by hypothesis. -/
theorem markedNonsplit_traceGauge (tr : L →ₗ[K] K) (τ : L) (hτ : tr τ = 1)
    (b : (J → L) → K)
    (hdegree : Module.finrank K L = 2)
    (hbar : ∀ w : L, algebraMap K L (Algebra.norm K w) = star w * w)
    (hbscale : ∀ (c : K) x, b (fun j => algebraMap K L c * x j) = c^2 * b x)
    (hQm : Measurable (markedQuadricNorm tr b : A → K))
    (hmT : Measurable fun x : V => (unitOfLive x.1 : L))
    (hmA : Measurable fun x : V => (qPivotUnit (K := K) x : K))
    (hmB : Measurable fun x : V => b x.2)
    [MeasurableSpace tr.toAddMonoidHom.ker]
    (he : Measurable (traceSplit tr.toAddMonoidHom (scalarTraceSection τ)
      (scalarTraceSection_rightInverse tr τ hτ)))
    (hi : Measurable (traceSplit tr.toAddMonoidHom (scalarTraceSection τ)
      (scalarTraceSection_rightInverse tr τ hτ)).symm)
    (μL : Measure L) [μL.IsAddHaarMeasure] [Regular μL] [SigmaFinite μL]
    (μK : Measure K) [μK.IsAddHaarMeasure] [Regular μK] [SigmaFinite μK]
    (μskew : Measure tr.toAddMonoidHom.ker) [SFinite μskew]
    (htrace : MeasurePreserving (traceSplit tr.toAddMonoidHom (scalarTraceSection τ)
      (scalarTraceSection_rightInverse tr τ hτ)) μL (μK.prod μskew))
    (hmod : ∀ t : Lˣ, distribHaarChar L t = distribHaarChar K (unitFieldNorm (K := K) t))
    (β : K) (I : Set K) (hI : MeasurableSet I) (hI0 : μK I ≠ 0) (hIfin : μK I ≠ ⊤)
    (c : K → K) (hc : Measurable c)
    (hscalar : ∀ s ∈ I, s ≠ 0 ∧ c s ≠ 0 ∧ c s ^ 2 * s = β ∧ ‖c s‖ = 1) :
    let μX := μL.prod (Measure.pi fun _ : J => μL)
    let μ := μX.prod μL
    let e := traceCoordinates tr.toAddMonoidHom (scalarTraceSection τ)
      (scalarTraceSection_rightInverse tr τ hτ)
      (fun x : V => unitOfLive x.1) (qPivotUnit (K := K)) (fun x : V => b x.2)
      hmT hmA hmB he hi
    let ν := traceGauge e (μX.prod μskew) β
    let Q := markedQuadricNorm tr b
    ν = (μK I)⁻¹ • Measure.map (fun z => scaleMarked (algebraMap K L (c (Q z))) z)
        (μ.restrict (Q ⁻¹' I)) ∧ ν {z : A | z.1.1 = 0 ∨ z.2 = 0} = 0 ∧
      ∀ g : A → A, MeasurePreserving g μ μ →
        (∀ z, markedQuadricNorm tr b (g z) = markedQuadricNorm tr b z) →
        (∀ r z, g (scaleMarked (algebraMap K L r) z) = scaleMarked (algebraMap K L r) (g z)) →
        MeasurePreserving g ν ν := by
  dsimp only
  let μX := μL.prod (Measure.pi fun _ : J => μL)
  let μ := μX.prod μL
  let μP := μX.prod μskew
  let tr₁ := tr.toAddMonoidHom
  let sec := scalarTraceSection (K := K) τ
  let hsec := scalarTraceSection_rightInverse tr τ hτ
  let T (x : V) := unitOfLive x.1
  let a (x : V) := qPivotUnit (K := K) x
  let Q := markedQuadricNorm tr b
  let e := traceCoordinates tr₁ sec hsec T a (fun x : V => b x.2) hmT hmA hmB he hi
  let ν := traceGauge e μP β
  have hp : MeasurePreserving e μ (μP.prod μK) :=
    traceCoordinates_measurePreserving tr₁ sec hsec T a (fun x : V => b x.2)
      hmT hmA hmB he hi μX μL μK μskew htrace (fun x => hmod (T x))
  let bad : Set A := {z | z.1.1 = 0 ∨ z.2 = 0}
  have hbad0 : μ bad = 0 := markedException_ambient_null (J := J) μL
  have hbad : MeasurableSet bad :=
    ((measurable_fst.comp measurable_fst) (measurableSet_singleton 0)).union
      (measurable_snd (measurableSet_singleton 0))
  have hQcompat (z : A) (hz : z.1.1 ≠ 0) : Q z = (e z).2 := by
    exact markedQuadricNorm_live tr b z hz hbar
  have hQae : Q =ᵐ[μ] fun z => (e z).2 := by
    have hz : ∀ᵐ z ∂μ, z ∉ bad := ae_iff.mpr (by simpa using hbad0)
    filter_upwards [hz] with z hz
    exact hQcompat z (fun h => hz (Or.inl h))
  let Nm (z : A) := scaleMarked (algebraMap K L (c (Q z))) z
  let Sc (s : K) (p : V × tr₁.ker) :=
    ((algebraMap K L (c s) * p.1.1, fun j => algebraMap K L (c s) * p.1.2 j), p.2)
  have hC : Measurable (fun z : A => algebraMap K L (c (Q z))) :=
    (continuous_algebraMap K L).measurable.comp (hc.comp hQm)
  have hNm : Measurable Nm :=
    ((hC.mul (measurable_fst.comp measurable_fst)).prodMk
      (measurable_pi_iff.mpr fun j => hC.mul
        ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)))).prodMk
      (hC.mul measurable_snd)
  have hSc (s : K) (hs : s ∈ I) : MeasurePreserving (Sc s) μP μP := by
    let u := Units.mk0 (c s) (hscalar s hs).2.1
    exact markedParameter_scale_preserving (J := J) μL μskew u (hscalar s hs).2.2.2
  have hPlive : ∀ᵐ p ∂μP, p.1.1 ≠ 0 := by
    apply ae_iff.mpr
    have hh : {p : V × tr₁.ker | ¬p.1.1 ≠ 0} =
      ({(0 : L)} ×ˢ (univ : Set (J → L))) ×ˢ (univ : Set tr₁.ker) := by ext p; simp
    rw [hh]
    dsimp only [μP, μX]
    rw [Measure.prod_prod, Measure.prod_prod, measure_singleton, zero_mul, zero_mul]
  have hreturn (s : K) (hs : s ∈ I) :
      ∀ᵐ p ∂μP, Nm (e.symm (p,s)) = e.symm (Sc s p, β) := by
    filter_upwards [hPlive] with p hpl
    let u : Kˣ := Units.mk0 (c s) (hscalar s hs).2.1
    let r := algebraMap K L (c s)
    have hr0 : r ≠ 0 := (map_ne_zero (algebraMap K L)).2 u.ne_zero
    have hpz : (e.symm (p,s)).1.1 = p.1.1 := rfl
    have hpQ : Q (e.symm (p,s)) = s := by
      rw [hQcompat _ (by rwa [hpz]), e.apply_symm_apply]
    have hTscaled : T (Sc s p).1 = Units.map (algebraMap K L) u * T p.1 := by
      apply Units.ext
      change (unitOfLive (r * p.1.1) : L) = r * (unitOfLive p.1.1 : L)
      rw [unitOfLive_val _ (mul_ne_zero hr0 hpl), unitOfLive_val _ hpl]
    have hAscaled : (a (Sc s p).1 : K) = (c s)^2 * (a p.1 : K) := by
      change (unitFieldNorm (K := K) (T (Sc s p).1) : K) = _
      rw [hTscaled]
      exact unitFieldNorm_scalar hdegree u (T p.1)
    have hratio : (β - b (Sc s p).1.2) / (a (Sc s p).1 : K) = (s - b p.1.2) / (a p.1 : K) := by
      rw [hAscaled, show b (Sc s p).1.2 = (c s)^2 * b p.1.2 from hbscale _ _,
        ← (hscalar s hs).2.2.1, ← mul_sub]
      exact mul_div_mul_left _ _ (pow_ne_zero _ u.ne_zero)
    change scaleMarked (algebraMap K L (c (Q (e.symm (p,s))))) (e.symm (p,s)) = _
    rw [hpQ]
    change ((Sc s p).1, r * ((T p.1 : L) *
        (traceSplit tr₁ sec hsec).symm ((s - b p.1.2)/(a p.1 : K),p.2))) =
      ((Sc s p).1, (T (Sc s p).1 : L) *
        (traceSplit tr₁ sec hsec).symm ((β - b (Sc s p).1.2)/(a (Sc s p).1 : K),p.2))
    rw [hratio,hTscaled]
    simp only [Units.val_mul, Units.coe_map, mul_assoc]
    rfl
  have hpre : ∀ z, Q z ∈ I → Nm z ∈ bad → z ∈ bad := by
    intro z hz
    have hcz : algebraMap K L (c (Q z)) ≠ 0 :=
      (map_ne_zero (algebraMap K L)).2 (hscalar _ hz).2.1
    change (algebraMap K L (c (Q z)) * z.1.1 = 0 ∨
      algebraMap K L (c (Q z)) * z.2 = 0) → z.1.1 = 0 ∨ z.2 = 0
    simp [hcz]
  have hjoin (g : A → A) (hg : MeasurePreserving g μ μ)
      (hgQ : ∀ z, Q (g z) = Q z)
      (hgC : ∀ r z, g (scaleMarked (algebraMap K L r) z) = scaleMarked (algebraMap K L r) (g z)) :
      ν bad = 0 ∧ MeasurePreserving g ν ν := by
    have hcomm (z : A) (_ : Q z ∈ I) : g (Nm z) = Nm (g z) := by
      simp only [Nm, hgQ, hgC]
    exact traceGauge_actualNorm e μ μP μK hp Q hQm hQae I hI hI0 hIfin β
      Nm hNm Sc hSc hreturn bad hbad hbad0 hpre g hg hgQ hcomm
  have heq : μ.restrict (Q ⁻¹' I) = μ.restrict ((fun z => (e z).2) ⁻¹' I) := by
    apply Measure.restrict_congr_set
    filter_upwards [hQae] with z hz
    change (Q z ∈ I) = ((e z).2 ∈ I)
    rw [hz]
  have hG := traceGauge_eq_normalizedShell e μ μP μK hp I hI hI0 hIfin β
    Nm hNm Sc hSc hreturn
  rw [← heq] at hG
  exact ⟨hG, (hjoin id (MeasurePreserving.id μ) (fun _ => rfl) (fun _ _ => rfl)).1,
    fun g hg hgQ hgC => (hjoin g hg hgQ hgC).2⟩

#print axioms markedNonsplit_traceGauge

end Liu.NonsplitTrace
