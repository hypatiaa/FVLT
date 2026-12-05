import ActualTopFloor
import UnitPivotPlaces

/-! Pin the chart of the top convolution to the single predicate used by
Liu: the original marked pivot is a unit in each local algebra. -/

open Matrix MeasureTheory Set
open Liu.FloorHaar Liu.Eq26TopOrbit

namespace Liu.Eq26TopFloor

variable {T I : Type*} [Fintype T] [Fintype I] [DecidableEq I]
  {F : T → Type*} [∀ t, CommRing (F t)] [∀ t, StarRing (F t)]
  [∀ t, TopologicalSpace (F t)] [∀ t, T2Space (F t)] [∀ t, IsTopologicalRing (F t)]
  [∀ t, ContinuousStar (F t)] [∀ t, MeasurableSpace (F t)]
  [∀ t, MeasurableSpace (Matrix I I (F t))ˣ]

/-- Both local constructors produce the argument hlocal with the same unit
predicate. Its chart law is carried through to the resulting semilocal gauge.
The original section is used only on the product of these local charts. -/
noncomputable abbrev actualUnitPivotTopFloor
    (J : ∀ t, Matrix I I (F t)) (N : ℕ) (z : I → ∀ t, F t) (j : I)
    (L : ∀ t, OrbitSection (topStabilizers J z t) (topFibres J N t))
    (hL : ∀ t (g : topGroups J t), ((L t).orbit g).val =
      (↑g.val⁻¹ : Matrix I I (F t)) *ᵥ (fun i => z i t))
    [∀ t, MeasurableMul₂ (topGroups J t)] [∀ t, MeasurableInv (topGroups J t)]
    [SecondCountableTopology (↥(semilocalStabilizer J z))]
    [BorelSpace (↥(semilocalStabilizer J z))]
    [MeasurableMul (↥(semilocalStabilizer J z))]
    [MeasurableInv (↥(semilocalStabilizer J z))]
    (O : ∀ t, Subring (F t))
    (hc : ∀ t, IsCompact (O t : Set (F t))) (ho : ∀ t, IsOpen (O t : Set (F t)))
    (θ : Measure (semilocalStabilizer J z)) [SigmaFinite θ] [θ.IsMulRightInvariant]
    (hθ : θ (actualIntegralStabilizer J N z L hL O hc ho) = 1)
    (chartLaw : ∀ t, Measure (topFibres J N t) → Prop)
    (hlocal : ∀ t, MeasurableSet (topPivotGood (J t) N j) ∧
      ∃ μ : Measure (topFibres J N t), SigmaFinite μ ∧ chartLaw t μ ∧
        μ (topPivotGood (J t) N j)ᶜ = 0 ∧
        ∀ g : topGroups J t, MeasurePreserving (orbitRight (L t) g) μ μ) :=
  actualTopFloor_from_localPlaces J N z L hL O hc ho θ hθ
    (fun t => topPivotGood (J t) N j) (fun t => (hlocal t).1)
    chartLaw (fun t => (hlocal t).2)

#print axioms actualUnitPivotTopFloor

end Liu.Eq26TopFloor
