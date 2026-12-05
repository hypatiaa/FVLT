import NonsplitTraceHaar
import SemilocalInvariantHaar

/-! The norm shell in Liu's trace coordinates disintegrates against the
literal skew-parameter product Haar. The normalization produces one measure
on the target value. -/

open Function Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace Liu.NonsplitTrace

open Liu.FloorHaar

section Shell

variable {A P K : Type*} [MeasurableSpace A] [MeasurableSpace P] [MeasurableSpace K]

/-- The weighted trace chart, after the two moduli cancel, gives product Haar
in the parameters and the norm value. This is its fixed-value gauge. -/
noncomputable def traceGauge (e : A ≃ᵐ P × K) (μP : Measure P) (β : K) : Measure A :=
  Measure.map (fun p => e.symm (p, β)) μP

theorem traceGauge_off_fibre (e : A ≃ᵐ P × K) (μP : Measure P) [MeasurableSingletonClass K]
    (β : K) : traceGauge e μP β {z | (e z).2 ≠ β} = 0 := by
  have hmeas : Measurable (fun p : P => e.symm (p, β)) :=
    e.symm.measurable.comp (measurable_id.prodMk measurable_const)
  have hB : MeasurableSet {z : A | (e z).2 ≠ β} :=
    ((measurable_snd.comp e.measurable) (measurableSet_singleton β)).compl
  rw [traceGauge, Measure.map_apply hmeas hB]
  simp [show (fun p : P => e.symm (p, β)) ⁻¹' {z | (e z).2 ≠ β} = ∅ by ext p; simp]

/-- A normalization that preserves each weighted trace parameter law sends a
norm shell to exactly its scalar Haar mass times the fixed-value gauge. -/
theorem map_traceShell_eq_smul_gauge (e : A ≃ᵐ P × K) (μ : Measure A)
    (μP : Measure P) (μK : Measure K) [SFinite μP] [SFinite μK]
    (he : MeasurePreserving e μ (μP.prod μK))
    (I : Set K) (hI : MeasurableSet I) (β : K)
    (N : A → A) (hN : Measurable N) (scale : K → P → P)
    (hscale : ∀ s ∈ I, MeasurePreserving (scale s) μP μP)
    (hNchart : ∀ s ∈ I, ∀ᵐ p ∂μP, N (e.symm (p,s)) = e.symm (scale s p, β)) :
    Measure.map N (μ.restrict ((fun z => (e z).2) ⁻¹' I)) = μK I • traceGauge e μP β := by
  let f (p : P) := e.symm (p, β)
  have hf : Measurable f := e.symm.measurable.comp (measurable_id.prodMk measurable_const)
  have hE : MeasurableSet ((univ : Set P) ×ˢ I) := MeasurableSet.univ.prod hI
  have hEP : e ⁻¹' ((univ : Set P) ×ˢ I) = (fun z => (e z).2) ⁻¹' I := by ext z; simp
  have her := he.restrict_preimage hE
  rw [hEP, ← Measure.prod_restrict, Measure.restrict_univ] at her
  apply (Measure.ext_iff_lintegral _).2
  intro F hF
  rw [traceGauge, lintegral_map hF hN, lintegral_smul_measure, lintegral_map hF hf]
  let H (z : P × K) := F (N (e.symm z))
  have hH : Measurable H := hF.comp (hN.comp e.symm.measurable)
  have hh (z : A) : F (N z) = H (e z) := by simp [H]
  simp_rw [hh]
  rw [← lintegral_map hH e.measurable, her.map_eq, lintegral_prod_symm _ hH.aemeasurable]
  have hc : ∀ s ∈ I, (∫⁻ p, H (p,s) ∂μP) = ∫⁻ p, F (f p) ∂μP := by
    intro s hs
    have han : (fun p => H (p,s)) =ᵐ[μP] (F ∘ f) ∘ scale s :=
      (hNchart s hs).mono fun p hp => congrArg F hp
    exact (lintegral_congr_ae han).trans ((hscale s hs).lintegral_comp (hF.comp hf))
  rw [setLIntegral_congr_fun hI hc, lintegral_const, restrict_apply_univ, mul_comm]
  rfl

/-- Recover the original norm-fibre gauge exactly from the ambient shell. -/
theorem traceGauge_eq_normalizedShell (e : A ≃ᵐ P × K) (μ : Measure A)
    (μP : Measure P) (μK : Measure K) [SFinite μP] [SFinite μK]
    (he : MeasurePreserving e μ (μP.prod μK))
    (I : Set K) (hI : MeasurableSet I) (hpos : μK I ≠ 0) (hfin : μK I ≠ ⊤) (β : K)
    (N : A → A) (hN : Measurable N) (scale : K → P → P)
    (hscale : ∀ s ∈ I, MeasurePreserving (scale s) μP μP)
    (hNchart : ∀ s ∈ I, ∀ᵐ p ∂μP, N (e.symm (p,s)) = e.symm (scale s p, β)) :
    traceGauge e μP β =
      (μK I)⁻¹ • Measure.map N (μ.restrict ((fun z => (e z).2) ⁻¹' I)) := by
  rw [map_traceShell_eq_smul_gauge e μ μP μK he I hI β N hN scale hscale hNchart,
    smul_smul, ENNReal.inv_mul_cancel hpos hfin, one_smul]

omit [MeasurableSpace K] in
/-- An exceptional locus of ambient measure zero stays null on the normalized
fibre if normalization cannot send a good point of the shell into that locus. -/
theorem normalized_shell_null (μ : Measure A) (q : A → K) (I : Set K)
    (N : A → A) (hN : Measurable N)
    (bad : Set A) (hbad : MeasurableSet bad) (hnull : μ bad = 0)
    (hpre : ∀ z, q z ∈ I → N z ∈ bad → z ∈ bad) :
    Measure.map N (μ.restrict (q ⁻¹' I)) bad = 0 := by
  rw [Measure.map_apply hN hbad, Measure.restrict_apply (hN hbad)]
  exact measure_mono_null (fun z hz => hpre z hz.2 hz.1) hnull

/-- Invariance of the normalized ambient measure transfers to the literal
chart gauge with its prescribed normalization. -/
theorem traceGauge_action_preserving (e : A ≃ᵐ P × K) (μ : Measure A)
    (μP : Measure P) (μK : Measure K) [SFinite μP] [SFinite μK]
    (he : MeasurePreserving e μ (μP.prod μK))
    (I : Set K) (hI : MeasurableSet I) (hpos : μK I ≠ 0) (hfin : μK I ≠ ⊤) (β : K)
    (N : A → A) (hN : Measurable N) (scale : K → P → P)
    (hscale : ∀ s ∈ I, MeasurePreserving (scale s) μP μP)
    (hNchart : ∀ s ∈ I, ∀ᵐ p ∂μP, N (e.symm (p,s)) = e.symm (scale s p, β))
    (g : A → A) (hg : MeasurePreserving g μ μ)
    (hqg : ∀ z, (e (g z)).2 = (e z).2)
    (hcomm : ∀ z, (e z).2 ∈ I → g (N z) = N (g z)) :
    MeasurePreserving g (traceGauge e μP β) (traceGauge e μP β) := by
  rw [traceGauge_eq_normalizedShell e μ μP μK he I hI hpos hfin β N hN scale hscale hNchart]
  have h := map_norm_shell_preserving μ (q := fun z => (e z).2) hg (measurable_snd.comp e.measurable)
    hI hqg hN hg.measurable hcomm
  refine ⟨h.measurable, ?_⟩
  rw [Measure.map_smul _ h.measurable.aemeasurable, h.map_eq]

/-- The full ambient norm is allowed to differ from the pivot formula on the
ambient null complement of the live chart. Invariance and nullity both use
the genuine global norm and the same original chart gauge. -/
theorem traceGauge_actualNorm (e : A ≃ᵐ P × K) (μ : Measure A)
    (μP : Measure P) (μK : Measure K) [SFinite μP] [SFinite μK]
    (he : MeasurePreserving e μ (μP.prod μK))
    (Q : A → K) (hQ : Measurable Q) (hQchart : Q =ᵐ[μ] fun z => (e z).2)
    (I : Set K) (hI : MeasurableSet I) (hpos : μK I ≠ 0) (hfin : μK I ≠ ⊤) (β : K)
    (N : A → A) (hN : Measurable N) (scale : K → P → P)
    (hscale : ∀ s ∈ I, MeasurePreserving (scale s) μP μP)
    (hNchart : ∀ s ∈ I, ∀ᵐ p ∂μP, N (e.symm (p,s)) = e.symm (scale s p, β))
    (bad : Set A) (hbad : MeasurableSet bad) (hbad0 : μ bad = 0)
    (hpre : ∀ z, Q z ∈ I → N z ∈ bad → z ∈ bad)
    (g : A → A) (hg : MeasurePreserving g μ μ)
    (hqg : ∀ z, Q (g z) = Q z) (hcomm : ∀ z, Q z ∈ I → g (N z) = N (g z)) :
    traceGauge e μP β bad = 0 ∧
      MeasurePreserving g (traceGauge e μP β) (traceGauge e μP β) := by
  have heq : μ.restrict (Q ⁻¹' I) = μ.restrict ((fun z => (e z).2) ⁻¹' I) := by
    apply Measure.restrict_congr_set
    filter_upwards [hQchart] with z hz
    change (Q z ∈ I) = ((e z).2 ∈ I)
    rw [hz]
  have hG := traceGauge_eq_normalizedShell e μ μP μK he I hI hpos hfin β
    N hN scale hscale hNchart
  rw [← heq] at hG
  rw [hG]
  have hnull := normalized_shell_null μ Q I N hN bad hbad hbad0 hpre
  have h := map_norm_shell_preserving μ hg hQ hI hqg hN hg.measurable hcomm
  refine ⟨?_, h.measurable, ?_⟩
  · rw [Measure.smul_apply, hnull, smul_zero]
  · rw [Measure.map_smul _ h.measurable.aemeasurable, h.map_eq]

end Shell

#print axioms map_traceShell_eq_smul_gauge
#print axioms traceGauge_eq_normalizedShell
#print axioms normalized_shell_null
#print axioms traceGauge_action_preserving
#print axioms traceGauge_actualNorm

end Liu.NonsplitTrace
