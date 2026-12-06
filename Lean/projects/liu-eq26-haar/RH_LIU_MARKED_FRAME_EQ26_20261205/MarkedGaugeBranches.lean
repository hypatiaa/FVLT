import MarkedNonsplitGaugeJoin
import MarkedMatrixSections
import OriginalMarkedPair

/-! Each branch returns its actual orbit section together with the gauge
on the same marked matrix fibre. The chart law is explicit in each branch. -/

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped Matrix

namespace Liu.Eq26TopFloor

open Liu.FloorHaar Liu.SplitTopPlace Liu.SplitPivotNull Liu.NonsplitTrace

set_option linter.overlappingInstances false

section Split

variable {K R : Type*} {n : ℕ} [NontriviallyNormedField K] [LocallyCompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [ProperSpace K] [SecondCountableTopology K]
  [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
  [CommRing R] [StarRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [IsOpenUnits R] [ContinuousStar R] [SecondCountableTopology R]
  [MeasurableSpace R] [BorelSpace R]
  [MeasurableSpace (Matrix (Fin (n+2)) (Fin (n+2)) R)ˣ]
  [BorelSpace (Matrix (Fin (n+2)) (Fin (n+2)) R)ˣ]

/-- Split chart and section in the order `u, v, orthogonal block`. -/
theorem split_markedFrame_local
    (ξ : R ≃+* K × K) (hξm : Measurable ξ) (hξi : Measurable ξ.symm)
    (hs : ∀ x, ξ (star x) = (ξ x).swap)
    (μK : Measure K) [μK.IsAddHaarMeasure] [Regular μK] [SigmaFinite μK]
    (B : (Matrix (Fin n) (Fin n) R)ˣ) (hB : (B.val)ᴴ = B.val)
    (N : ℕ) (hN : N ≠ 0) (hu : IsUnit (-(N : R))) (z : Fin (n+2) → R)
    (hz : z ∈ topNormFibre (markedFrameGram B.val) N) :
    let G := LiuGluedFactors.markedFrameGramUnit B
    let hG := markedFrameGram_hermitian B.val hB
    let p := topPivotGood G.val N (Fin.succ 0)
    ∃ O : OrbitSection (topMarkedStabilizer G.val z) (topNormFibre G.val N),
      (∀ g, (O.orbit g).val = (↑g.val⁻¹ : Matrix (Fin (n+2)) (Fin (n+2)) R) *ᵥ z) ∧
      MeasurableSet p ∧ ∃ μ : Measure (topNormFibre G.val N), SigmaFinite μ ∧
        Measure.map (Subtype.val ∘ actualSplitNormCoordinates ξ hξm hξi hs G hG N) μ =
          gaugeY μK (Fin.succ 0) (-(N : K)) ∧ μ pᶜ = 0 ∧
          ∀ g, MeasurePreserving (orbitRight O g) μ μ := by
  let G := LiuGluedFactors.markedFrameGramUnit B
  have hG : G.valᴴ = G.val := markedFrameGram_hermitian B.val hB
  obtain ⟨O,hO⟩ := exists_matrixOrbitSection_split ξ hs G.val hG N hu z hz
  have hjk (i : Fin (n+2)) : firstFactor ξ G i 0 = if i = Fin.succ 0 then 1 else 0 := by
    classical
    change (ξ (markedFrameGram B.val i 0)).1 = _
    rw [markedFrameGram_mate]
    split <;> simp
  exact ⟨O, hO, splitPlace_unitPivot ξ hξm hξi hs μK G hG (Fin.succ 0) (Fin.succ 0) 0 hjk
    N hN z O hO⟩

end Split

section Fixed

variable {K L : Type*} {n : ℕ} [NontriviallyNormedField K] [NontriviallyNormedField L]
  [NormedAlgebra K L] [FiniteDimensional K L] [CompleteSpace K]
  [MeasurableSpace K] [MeasurableSpace L] [BorelSpace K] [BorelSpace L]
  [SecondCountableTopology K] [SecondCountableTopology L] [StarRing L] [ContinuousStar L]
  [CharZero K] [CharZero L] [LocallyCompactSpace K] [LocallyCompactSpace L] [ProperSpace L]
  [IsUltrametricDist K] [MeasurableSpace (Matrix (Fin (n+2)) (Fin (n+2)) L)ˣ]
  [BorelSpace (Matrix (Fin (n+2)) (Fin (n+2)) L)ˣ]

local notation "tr" => Algebra.trace K L

/-- Nonsplit chart and section in the same original marked order. -/
theorem nonsplit_markedFrame_local
    (B : (Matrix (Fin n) (Fin n) L)ˣ) (hB : B.valᴴ = B.val)
    (N : ℕ) (hN : N ≠ 0) (z : Fin (n+2) → L) (hz : z ∈ topNormFibre (markedFrameGram B.val) N)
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
    let G := markedFrameGram B.val
    let p := topPivotGood G N (Fin.succ 0)
    ∃ O : OrbitSection (topMarkedStabilizer G z) (topNormFibre G N),
      (∀ g, (O.orbit g).val = (↑g.val⁻¹ : Matrix (Fin (n+2)) (Fin (n+2)) L) *ᵥ z) ∧
      MeasurableSet p ∧ ∃ ν : Measure (topNormFibre G N), SigmaFinite ν ∧
        Measure.map (markedAmbientCoordinates 0 0 ∘ Subtype.val) ν =
          traceGauge (fixedMarkedTraceChart B.val τ hτ ht hn)
            ((μL.prod (Measure.pi fun _ : Fin n => μL)).prod μβ) (-(N : K)) ∧
        ν pᶜ = 0 ∧ ∀ g, MeasurePreserving (orbitRight O g) ν ν := by
  let G := markedFrameGram B.val
  obtain ⟨O,hO⟩ := exists_matrixOrbitSection_field G (markedFrameGram_hermitian B.val hB) N hN z hz
  have hdet : G.det ≠ 0 := (isUnit_iff_ne_zero.mp
    ((LiuGluedFactors.markedFrameGramUnit B).isUnit.map Matrix.detMonoidHom))
  exact ⟨O,hO,nonsplit_markedFrame_unitPivot B.val hB hdet N hN z O hO hfix ht hn hd τ hτ
    μK μL μβ htrace hmod⟩

end Fixed

#print axioms split_markedFrame_local
#print axioms nonsplit_markedFrame_local

end Liu.Eq26TopFloor
