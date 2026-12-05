import ActualNonsplitTopPlace
import TopFloorNormalization
import CompactIntegralCell

/-! Assemble the original semilocal Gram floor and compare its section
convolution using the compact integral stabilizer of the marked vector. -/

open Function Matrix MeasureTheory MeasureTheory.Measure Set Topology TopologicalSpace
open scoped ENNReal Matrix Pointwise

namespace Liu.Eq26TopFloor

open Liu.Eq26TopOrbit Liu.FloorHaar LiuGluedFactors

variable {T I : Type*} [Fintype T] [Fintype I] [DecidableEq I]
  {F : T → Type*} [∀ t, CommRing (F t)] [∀ t, StarRing (F t)]
  [∀ t, TopologicalSpace (F t)] [∀ t, T2Space (F t)] [∀ t, IsTopologicalRing (F t)]
  [∀ t, ContinuousStar (F t)] [∀ t, MeasurableSpace (F t)]
  [∀ t, MeasurableSpace (Matrix I I (F t))ˣ]

abbrev topGroups (J : ∀ t, Matrix I I (F t)) := fun t => topGramGroup (J t)
abbrev topFibres (J : ∀ t, Matrix I I (F t)) (N : ℕ) := fun t => topNormFibre (J t) N
abbrev topStabilizers (J : ∀ t, Matrix I I (F t)) (z : I → ∀ t, F t) :=
  fun t => topMarkedStabilizer (J t) (fun i => z i t)
abbrev semilocalStabilizer (J : ∀ t, Matrix I I (F t)) (z : I → ∀ t, F t) :=
  Subgroup.pi Set.univ (topStabilizers J z)

variable (J : ∀ t, Matrix I I (F t)) (N : ℕ) (z : I → ∀ t, F t)

variable (L : ∀ t, OrbitSection ((topStabilizers J z) t) ((topFibres J N) t))
  (hL : ∀ t (g : (topGroups J) t), ((L t).orbit g).val =
    (↑g.val⁻¹ : Matrix I I (F t)) *ᵥ (fun i => z i t))

/-- This is the compact subgroup K_T ∩ G_n in the original glued integral
basis, with no principal-level restriction imposed on its Haar normalization. -/
def actualIntegralStabilizer (O : ∀ t, Subring (F t))
    (hc : ∀ t, IsCompact (O t : Set (F t))) (ho : ∀ t, IsOpen (O t : Set (F t))) :
    PositiveCompacts (semilocalStabilizer J z) :=
  topIntegralStabilizerPositiveCompact (topGroups J) (topStabilizers J z) O (fun t => isClosed_unitaryGram (J t))
    (topStabilizer_isClosed (topGroups J) (topFibres J N) z (topStabilizers J z) L hL) hc ho

theorem mem_actualIntegralStabilizer (O : ∀ t, Subring (F t))
    (hc : ∀ t, IsCompact (O t : Set (F t))) (ho : ∀ t, IsOpen (O t : Set (F t)))
    (g : (semilocalStabilizer J z)) :
    g ∈ actualIntegralStabilizer J N z L hL O hc ho ↔
      ∀ t, integralMatrixUnit (O t) ((g.val t).val) :=
  mem_topIntegralStabilizerPositiveCompact (topGroups J) (topStabilizers J z) O (fun t => isClosed_unitaryGram (J t))
    (topStabilizer_isClosed (topGroups J) (topFibres J N) z (topStabilizers J z) L hL) hc ho g

theorem actualIntegralStabilizer_inv (O : ∀ t, Subring (F t))
    (hc : ∀ t, IsCompact (O t : Set (F t))) (ho : ∀ t, IsOpen (O t : Set (F t))) :
    (↑(actualIntegralStabilizer J N z L hL O hc ho) : Set (semilocalStabilizer J z))⁻¹ =
      (↑(actualIntegralStabilizer J N z L hL O hc ho) : Set (semilocalStabilizer J z)) :=
  topIntegralStabilizerPositiveCompact_inv (topGroups J) (topStabilizers J z) O (fun t => isClosed_unitaryGram (J t))
    (topStabilizer_isClosed (topGroups J) (topFibres J N) z (topStabilizers J z) L hL) hc ho

section Measure

variable [∀ t, MeasurableMul₂ ((topGroups J) t)] [∀ t, MeasurableInv ((topGroups J) t)]
  [SecondCountableTopology (↥(semilocalStabilizer J z))] [BorelSpace (↥(semilocalStabilizer J z))]
  [MeasurableMul (↥(semilocalStabilizer J z))] [MeasurableInv (↥(semilocalStabilizer J z))]

/-- Assemble the normalized top floor for this Gram datum. The local witness
must carry its original chart law. The output derives hν, identifies the
terminal right Haar, and recovers precisely this ν from the original floor. -/
theorem actualTopFloor_from_localPlaces (O : ∀ t, Subring (F t))
    (hc : ∀ t, IsCompact (O t : Set (F t))) (ho : ∀ t, IsOpen (O t : Set (F t)))
    (θ : Measure (semilocalStabilizer J z)) [SigmaFinite θ] [θ.IsMulRightInvariant]
    (hθ : θ (actualIntegralStabilizer J N z L hL O hc ho) = 1)
    (good : ∀ t, Set ((topFibres J N) t)) (hg : ∀ t, MeasurableSet (good t))
    (chartLaw : ∀ t, Measure ((topFibres J N) t) → Prop)
    (hlocal : ∀ t, ∃ μ : Measure ((topFibres J N) t), SigmaFinite μ ∧ chartLaw t μ ∧
       μ (good t)ᶜ = 0 ∧ ∀ g : (topGroups J) t, MeasurePreserving (orbitRight (L t) g) μ μ)
    (s : (TopFibre (topFibres J N)) → (∀ t, (topGroups J) t)) (hs : Measurable s)
    (hsec : ∀ y ∈ (fibreCoordinates (topFibres J N)) ⁻¹' univ.pi good,
      topInverseOrbit (topGroups J) (topFibres J N) z (topStabilizers J z) L hL (s y) = y) :
    let A := actualIntegralStabilizer J N z L hL O hc ho
    let OS := topOrbitSection (topGroups J) (topFibres J N) z (topStabilizers J z) L hL
    let D := (fibreCoordinates (topFibres J N)) ⁻¹' univ.pi good
    ∃ μ : ∀ t, Measure ((topFibres J N) t), (∀ t, chartLaw t (μ t)) ∧
      let ν := semilocalOrbitMeasure μ (fibreCoordinates (topFibres J N))
      let original := Measure.map (fun p : (semilocalStabilizer J z) × (TopFibre (topFibres J N)) => p.1.val * s p.2) (θ.prod (ν.restrict D))
      SigmaFinite ν ∧ ν Dᶜ = 0 ∧
      (∀ g, MeasurePreserving (orbitRight OS g) ν ν) ∧
      θ = normalizedStabilizerRight A ∧
      original = floorMeasure OS (normalizedStabilizerRight A) ν ∧
      original.IsMulRightInvariant ∧
      Measure.map OS.orbit (original.restrict
        ((orbitCoordinates OS) '' ((A : Set (semilocalStabilizer J z)) ×ˢ (univ : Set (TopFibre (topFibres J N)))))) = ν := by
  dsimp only
  obtain ⟨μ,hchart,hσ,hnull,hν⟩ := topGauge_from_local_witnesses (topGroups J) (topFibres J N) z (topStabilizers J z) L hL good chartLaw hlocal
  let ν := semilocalOrbitMeasure μ (fibreCoordinates (topFibres J N))
  let D := (fibreCoordinates (topFibres J N)) ⁻¹' univ.pi good
  let A := actualIntegralStabilizer J N z L hL O hc ho
  let OS := topOrbitSection (topGroups J) (topFibres J N) z (topStabilizers J z) L hL
  let _ : SigmaFinite ν := hσ
  have hD : MeasurableSet D := (fibreCoordinates (topFibres J N)).measurable (MeasurableSet.pi
    (Set.to_countable univ) (fun t _ => hg t))
  exact ⟨μ,hchart,hσ,hnull,hν,
    liu_topFloor_matches_original OS ν hν A
      (actualIntegralStabilizer_inv J N z L hL O hc ho) θ hθ D hD hnull s hs hsec⟩

end Measure

#print axioms actualIntegralStabilizer
#print axioms mem_actualIntegralStabilizer
#print axioms actualTopFloor_from_localPlaces

end Liu.Eq26TopFloor

