import ActualTopGram
import NonsplitLocalOrbit

/-! Supply the nonsplit witness directly on the original Gram fibre of norm
-N rather than asking the semilocal assembly for a right-invariant measure. -/

open Function Matrix MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Matrix

namespace Liu.Eq26TopFloor

open Liu.FloorHaar Liu.NonsplitUnitary

variable {K L I : Type*} [NormedField K] [CharZero K]
  [NontriviallyNormedField L] [StarRing L] [Algebra K L] [Fintype I] [DecidableEq I]
  [MeasurableSpace L]

/-- The fixed-field norm and the L-valued Gram norm describe the same fibre
because the fixed field embeds in the local quadratic extension. -/
def topNonsplitFibreCoordinates (J : Matrix I I L) (N : ℕ) (Q : (I → L) → K)
    (hQ : ∀ x, algebraMap K L (Q x) = hermitianNorm J x) :
    ↥(topNormFibre J N) ≃ᵐ HermitianFibre Q (-(N : K)) where
  toFun x := by
    refine ⟨x.val, (algebraMap K L).injective ?_⟩
    calc
      algebraMap K L (Q x.val) = hermitianNorm J x.val := hQ x.val
      _ = -(N : L) := x.property
      _ = algebraMap K L (-(N : K)) := by simp
  invFun x := by
    refine ⟨x.val, ?_⟩
    change hermitianNorm J x.val = -(N : L)
    calc
      _ = algebraMap K L (Q x.val) := (hQ x.val).symm
      _ = algebraMap K L (-(N : K)) := congrArg _ x.property
      _ = -(N : L) := by simp
  left_inv x := Subtype.ext rfl
  right_inv x := Subtype.ext rfl
  measurable_toFun := measurable_subtype_coe.subtype_mk
  measurable_invFun := measurable_subtype_coe.subtype_mk

variable [IsUltrametricDist K] [CompleteSpace K] [LocallyCompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  [ProperSpace L] [BorelSpace L] [MeasurableAdd₂ L] [MeasurableMul₂ L]

set_option linter.overlappingInstances false in
/-- Construct the normalized nonsplit measure on the literal local norm -N
fibre, with the original Gram group and inverse action. The same shell
appears in the ambient identity used for the Liu trace-chart match. -/
theorem exists_actualNonsplitTopPlace
    (μK : Measure K) [μK.IsAddHaarMeasure]
    (μL : Measure L) [μL.IsAddHaarMeasure] [Regular μL] [SigmaFinite μL]
    (J : Matrix I I L) [MeasurableSpace (Matrix I I L)ˣ]
    (hJ : J.det ≠ 0) (hstar : Continuous (star : L → L))
    (Q : (I → L) → K) (hQ : ∀ x, algebraMap K L (Q x) = hermitianNorm J x)
    (hQmeas : Measurable Q) (hAlg : Isometry (algebraMap K L))
    (hfixed : ∀ a : K, star (algebraMap K L a) = algebraMap K L a)
    (N : ℕ) (hN : N ≠ 0) (z : I → L)
    (O : OrbitSection (topMarkedStabilizer J z) (topNormFibre J N))
    (horbit : ∀ g, (O.orbit g).val = (↑(g.val⁻¹) : Matrix I I L) *ᵥ z) :
    ∃ (shell : Set K) (c : K → K) (ν : Measure (topNormFibre J N)),
      IsCompact shell ∧ IsOpen shell ∧ -(N : K) ∈ shell ∧ μK shell ≠ 0 ∧ μK shell ≠ ⊤ ∧
      Measurable c ∧
      (∀ s ∈ shell, s ≠ 0 ∧ c s ≠ 0 ∧ c s ^ 2 * s = -(N : K) ∧ ‖c s‖ = 1) ∧
      Measure.map Subtype.val ν = (μK shell)⁻¹ • Measure.map (normalizeHermitian Q c)
        ((Measure.pi fun _ : I => μL).restrict (Q ⁻¹' shell)) ∧
      SigmaFinite ν ∧ (∀ i : I, ν {x | x.val i = 0} = 0) ∧
      (∀ g, MeasurePreserving (orbitRight O g) ν ν) := by
  let e := topNonsplitFibreCoordinates J N Q hQ
  let O' := transportOrbitSection O e
  have hβ : -(N : K) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hN)
  obtain ⟨shell,c,ρ,hcpt,ho,hmem,hpos,hfin,hc,hscalar,hm,hσ,hzero,hinv⟩ :=
    exists_nonsplitOrbitGauge μK μL J hJ hstar Q hQ hQmeas hfixed hAlg hβ O'
      (topGramGroup J).subtype (fun g => g.property) z horbit
  let _ : SigmaFinite ρ := hσ
  let ν := Measure.map e.symm ρ
  have hval : (fun x : topNormFibre J N => x.val) ∘ e.symm =
      (fun x : HermitianFibre Q (-(N : K)) => x.val) := rfl
  have hν : (Measure.map (fun x : topNormFibre J N => x.val) ν) =
      (μK shell)⁻¹ • Measure.map (normalizeHermitian Q c)
        ((Measure.pi fun _ : I => μL).restrict (Q ⁻¹' shell)) := by
    unfold ν
    rw [Measure.map_map measurable_subtype_coe e.symm.measurable, hval]
    exact hm
  refine ⟨shell,c,ν,hcpt,ho,hmem,hpos,hfin,hc,hscalar,hν,e.symm.sigmaFinite_map,?_,?_⟩
  · intro i
    exact (transferPlaceWitness O e ρ hinv {x | x.val i = 0} (hzero i)).2.1
  · exact (transferPlaceWitness O e ρ hinv ∅ (measure_empty (μ := ρ))).2.2

#print axioms exists_actualNonsplitTopPlace

end Liu.Eq26TopFloor
