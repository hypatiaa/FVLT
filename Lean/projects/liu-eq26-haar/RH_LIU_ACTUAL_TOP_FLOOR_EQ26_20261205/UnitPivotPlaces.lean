import ActualNonsplitTopPlace
import SplitTopPlace

/-! The selected split and nonsplit charts use one common geometric domain:
the actual marked hyperbolic pivot is a unit. -/

open Function Matrix MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Matrix

namespace Liu.Eq26TopFloor

open Liu.FloorHaar Liu.SplitTopPlace Liu.SplitPivotNull Liu.NonsplitUnitary

/-- Use the original marked pivot coordinate for both kinds of local place. -/
def topPivotGood {R I : Type*} [CommRing R] [StarRing R] [Fintype I] [DecidableEq I]
    (J : Matrix I I R) (N : ℕ) (j : I) : Set (topNormFibre J N) :=
  {x | IsUnit (x.val j)}

section Split

variable {K R : Type*} [NontriviallyNormedField K] [LocallyCompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [ProperSpace K] [SecondCountableTopology K]
  [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
  [CommRing R] [StarRing R] [MeasurableSpace R]

set_option linter.overlappingInstances false in
/-- The split gauge supplies the actual unit-pivot chart law and its full
measure domain on the original matrix group. -/
theorem splitPlace_unitPivot {n : ℕ} (ξ : R ≃+* K × K)
    (hξm : Measurable ξ) (hξi : Measurable ξ.symm)
    (hstar : ∀ r, ξ (star r) = (ξ r).swap)
    (μK : Measure K) [μK.IsAddHaarMeasure] [Regular μK] [SigmaFinite μK]
    (J : (Matrix (Fin (n+2)) (Fin (n+2)) R)ˣ) [MeasurableSpace (Matrix (Fin (n+2)) (Fin (n+2)) R)ˣ]
    (hJ : (J.val : Matrix (Fin (n+2)) (Fin (n+2)) R)ᴴ = J.val)
    (i j k : Fin (n+2))
    (hjk : ∀ l, (firstFactor ξ J : Matrix (Fin (n+2)) (Fin (n+2)) K) l k =
      if l = j then 1 else 0)
    (N : ℕ) (hN : N ≠ 0) (z : Fin (n+2) → R)
    (O : OrbitSection (topMarkedStabilizer J.val z) (topNormFibre J.val N))
    (hO : ∀ g, (O.orbit g).val = (↑g.val⁻¹ : Matrix (Fin (n+2)) (Fin (n+2)) R) *ᵥ z) :
    let e := actualSplitNormCoordinates ξ hξm hξi hstar J hJ N
    MeasurableSet (topPivotGood J.val N j) ∧
    ∃ ν : Measure (topNormFibre J.val N), SigmaFinite ν ∧
      Measure.map (Subtype.val ∘ e) ν = gaugeY μK i (-(N : K)) ∧
      ν (topPivotGood J.val N j)ᶜ = 0 ∧
      ∀ g, MeasurePreserving (orbitRight O g) ν ν := by
  let e := actualSplitNormCoordinates ξ hξm hξi hstar J hJ N
  obtain ⟨ν,he,hσ,hnull,hinv⟩ := exists_actualSplitTopPlace ξ hξm hξi hstar μK
    J hJ i j k N hN O (topGramGroup J.val).subtype (fun g => g.property) z hO
  let bad : Set (topNormFibre J.val N) := {x | (e x).val.1 j = 0 ∨ (e x).val.2 k = 0}
  have hbad : (topPivotGood J.val N j)ᶜ = bad := by
    ext x
    have hh : (e x).val.2 k = (ξ (x.val j)).2 :=
      splitMarkedCoordinates_copivot ξ hξm hξi J j k hjk x.val
    have hu : IsUnit (ξ (x.val j)) ↔ IsUnit (x.val j) := by
      constructor
      · intro h
        simpa using h.map ξ.symm.toMonoidHom
      · intro h
        exact h.map ξ.toMonoidHom
    change (¬ IsUnit (x.val j)) ↔ (ξ (x.val j)).1 = 0 ∨ (e x).val.2 k = 0
    rw [hh, ← hu, Prod.isUnit_iff, isUnit_iff_ne_zero, isUnit_iff_ne_zero]
    by_cases h : (ξ (x.val j)).1 = 0 <;> simp [h]
  have hem := measurable_subtype_coe.comp e.measurable
  have hm : MeasurableSet bad :=
    (((measurable_pi_apply j).comp (measurable_fst.comp hem)) (measurableSet_singleton 0)).union
      (((measurable_pi_apply k).comp (measurable_snd.comp hem)) (measurableSet_singleton 0))
  refine ⟨?_,ν,hσ,he,?_,hinv⟩
  · have hg : MeasurableSet (topPivotGood J.val N j)ᶜ := hbad.symm ▸ hm
    simpa only [compl_compl] using hg.compl
  · rw [hbad]
    exact hnull

end Split

section Nonsplit

variable {K L I : Type*} [NormedField K] [CharZero K] [CompleteSpace K]
  [IsUltrametricDist K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [NontriviallyNormedField L] [StarRing L] [Algebra K L] [Fintype I] [DecidableEq I]
  [MeasurableSpace L] [ProperSpace L] [BorelSpace L] [MeasurableAdd₂ L] [MeasurableMul₂ L]

set_option linter.overlappingInstances false in
/-- The nonsplit gauge uses the same original unit-pivot condition. Its
ambient normalization equality pins the trace-chart witness. -/
theorem nonsplitPlace_unitPivot
    (μK : Measure K) [μK.IsAddHaarMeasure]
    (μL : Measure L) [μL.IsAddHaarMeasure] [Regular μL] [SigmaFinite μL]
    (J : Matrix I I L) [MeasurableSpace (Matrix I I L)ˣ]
    (hJ : J.det ≠ 0) (hstar : Continuous (star : L → L))
    (Q : (I → L) → K) (hQ : ∀ x, algebraMap K L (Q x) = hermitianNorm J x)
    (hQmeas : Measurable Q) (hAlg : Isometry (algebraMap K L))
    (hfixed : ∀ a : K, star (algebraMap K L a) = algebraMap K L a)
    (N : ℕ) (hN : N ≠ 0) (z : I → L) (j : I)
    (O : OrbitSection (topMarkedStabilizer J z) (topNormFibre J N))
    (hO : ∀ g, (O.orbit g).val = (↑g.val⁻¹ : Matrix I I L) *ᵥ z) :
    MeasurableSet (topPivotGood J N j) ∧
    ∃ ν : Measure (topNormFibre J N), SigmaFinite ν ∧
      (∃ (shell : Set K) (c : K → K), IsCompact shell ∧ IsOpen shell ∧
        -(N : K) ∈ shell ∧ μK shell ≠ 0 ∧ μK shell ≠ ⊤ ∧ Measurable c ∧
        (∀ s ∈ shell, s ≠ 0 ∧ c s ≠ 0 ∧ c s ^ 2 * s = -(N : K) ∧ ‖c s‖ = 1) ∧
        Measure.map Subtype.val ν = (μK shell)⁻¹ • Measure.map (normalizeHermitian Q c)
          ((Measure.pi fun _ : I => μL).restrict (Q ⁻¹' shell))) ∧
      ν (topPivotGood J N j)ᶜ = 0 ∧
      ∀ g, MeasurePreserving (orbitRight O g) ν ν := by
  obtain ⟨shell,c,ν,hcompact,hopen,hpoint,h0,hfin,hm,hc,hmap,hσ,hnull,hinv⟩ :=
    exists_actualNonsplitTopPlace μK μL J hJ hstar Q hQ hQmeas hAlg hfixed N hN z O hO
  have hG : (topPivotGood J N j)ᶜ = {x : topNormFibre J N | x.val j = 0} := by
    ext x
    simp [topPivotGood, isUnit_iff_ne_zero]
  refine ⟨?_,ν,hσ,⟨shell,c,hcompact,hopen,hpoint,h0,hfin,hm,hc,hmap⟩,?_,hinv⟩
  · have hzero : MeasurableSet {x : topNormFibre J N | x.val j = 0} :=
      ((measurable_pi_apply j).comp measurable_subtype_coe) (measurableSet_singleton 0)
    have hg : MeasurableSet (topPivotGood J N j)ᶜ := hG.symm ▸ hzero
    simpa only [compl_compl] using hg.compl
  · rw [hG]
    exact hnull j

end Nonsplit

#print axioms splitPlace_unitPivot
#print axioms nonsplitPlace_unitPivot

end Liu.Eq26TopFloor
