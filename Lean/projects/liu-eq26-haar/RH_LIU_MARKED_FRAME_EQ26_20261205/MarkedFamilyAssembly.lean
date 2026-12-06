import CompactCompletionTopFloor
import OriginalMarkedPair
import MarkedPlaceModels

/-! Put the independently constructed chart witnesses on the original
coefficient rings into the simultaneous local input of the top floor. -/

open Function Matrix MeasureTheory NumberField Set
open Liu.TopPlaces Liu.FloorHaar Liu.FixedCompletion LiuGluedFactors
open scoped Matrix

namespace Liu.Eq26TopFloor

noncomputable section

set_option linter.style.haveILetI false

section ScalarTransport

variable {R A : Type*} [CommRing R] [CommRing A] {n : ℕ}

/-- Formation of the marked Gram commutes with the coefficient embedding. -/
theorem markedFrameGram_map (f : R →+* A) (B : Matrix (Fin n) (Fin n) R) :
    (markedFrameGram B).map f = markedFrameGram (B.map f) := by
  ext i j
  refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun i'' => ?_) i') i <;>
    refine Fin.cases ?_ (fun j' => Fin.cases ?_ (fun j'' => ?_) j') j <;>
    simp [markedFrameGram, -Fin.succ_zero_eq_one, -Fin.succ_zero_eq_one']

end ScalarTransport

section GlobalMark

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable (S : Finset (FinitePlace E)) (stable : ∀ w ∈ S, conjugatePlace w ∈ S)
variable (o : PlaceOrbit S stable)

/-- The original exceptional denominator is mapped to each completion;
it is an ambient field unit and can fail to be an integral unit. -/
def markedOrbitPi (π : Eˣ) : (orbitCompletion S stable o)ˣ :=
  Units.map (orbitCompletionEmbedding S stable o).toMonoidHom π

theorem markedOrbitPi_scale (π : Eˣ) (N : ℕ)
    (hπ : (π : E) * IsCMField.complexConj E (π : E) = (N : E)) :
    letI := orbitCompletionStarRing (S := S) (stable := stable) o
    scale (markedOrbitPi S stable o π) = (N : orbitCompletion S stable o) := by
  letI := orbitCompletionStarRing (S := S) (stable := stable) o
  change orbitCompletionEmbedding S stable o (π : E) *
    star (orbitCompletionEmbedding S stable o (π : E)) = _
  rw [orbitCompletionStar_embedding, ← map_mul, hπ, map_natCast]

/-- The global norm of the exceptional scalar gives the fibre membership of
the very same marked last vector in every finite orbit. -/
theorem markedOrbitLastVector_mem (B : Matrix (Fin n) (Fin n) (orbitCompletion S stable o))
    (π : Eˣ) (N : ℕ) (hπ : (π : E) * IsCMField.complexConj E (π : E) = (N : E))
    (τ : orbitCompletion S stable o)
    (hτ : letI := orbitCompletionStarRing (S := S) (stable := stable) o; τ + star τ = 1) :
    letI := orbitCompletionStarRing (S := S) (stable := stable) o
    markedFrameLastVector (markedOrbitPi S stable o π) τ ∈ topNormFibre (markedFrameGram B) N := by
  letI := orbitCompletionStarRing (S := S) (stable := stable) o
  exact markedFrameLastVector_mem B _ τ hτ N (markedOrbitPi_scale S stable o π N hπ)

/-- The integral box in the normalized matrix coordinates is the original
glued lattice for the actual valuation integer rings. -/
theorem markedOrbitFrame_integral_iff (π : Eˣ) (N : ℕ)
    (hπ : (π : E) * IsCMField.complexConj E (π : E) = (N : E))
    (τ : orbitCompletion S stable o) (hτ : τ ∈ orbitIntegerRing S stable o)
    (a : Coordinates (Fin n) (orbitCompletion S stable o)) :
    letI := orbitCompletionStarRing (S := S) (stable := stable) o
    (∀ i, markedFinCoordinates a i ∈ orbitIntegerRing S stable o) ↔
      gluedChart (markedOrbitPi S stable o π) (markedChange (markedOrbitPi S stable o π) τ a) ∈
        gluedLattice (orbitIntegerRing S stable o) (markedOrbitPi S stable o π) := by
  letI := orbitCompletionStarRing (S := S) (stable := stable) o
  have hc (m : ℕ) : (m : orbitCompletion S stable o) ∈ orbitIntegerRing S stable o := by
    induction m with
    | zero => exact (orbitIntegerRing S stable o).zero_mem
    | succ m hm =>
      rw [Nat.cast_succ]
      exact (orbitIntegerRing S stable o).add_mem hm (orbitIntegerRing S stable o).one_mem
  have hN : scale (markedOrbitPi S stable o π) ∈ orbitIntegerRing S stable o := by
    rw [markedOrbitPi_scale S stable o π N hπ]
    exact hc N
  exact markedFrame_integral_iff _ _ τ hN hτ a

end GlobalMark

section LocalWitness

variable {R I : Type*} [CommRing R] [StarRing R] [Fintype I] [DecidableEq I]
  [MeasurableSpace R] [MeasurableSpace (Matrix I I R)ˣ]

/-- An orbit lift and the invariant gauge on the same original fibre.
`chartLaw` retains the normalized equality proved by the relevant branch. -/
structure MarkedLocalWitness (J : Matrix I I R) (N : ℕ) (z : I → R) (j : I)
    (chartLaw : Measure (topNormFibre J N) → Prop) where
  sectionData : OrbitSection (topMarkedStabilizer J z) (topNormFibre J N)
  inverseOrbit : ∀ g, (sectionData.orbit g).val = (↑g.val⁻¹ : Matrix I I R) *ᵥ z
  pivotMeasurable : MeasurableSet (topPivotGood J N j)
  gauge : Measure (topNormFibre J N)
  gaugeSigmaFinite : SigmaFinite gauge
  gaugeChart : chartLaw gauge
  pivotNull : gauge (topPivotGood J N j)ᶜ = 0
  gaugeInvariant : ∀ g, MeasurePreserving (orbitRight sectionData g) gauge gauge

theorem markedLocalWitness_nonempty {J : Matrix I I R} {N : ℕ} {z : I → R} {j : I}
    {chartLaw : Measure (topNormFibre J N) → Prop}
    (L : OrbitSection (topMarkedStabilizer J z) (topNormFibre J N))
    (hL : ∀ g, (L.orbit g).val = (↑g.val⁻¹ : Matrix I I R) *ᵥ z)
    (hchart : MeasurableSet (topPivotGood J N j) ∧
      ∃ μ : Measure (topNormFibre J N), SigmaFinite μ ∧ chartLaw μ ∧
        μ (topPivotGood J N j)ᶜ = 0 ∧
        ∀ g, MeasurePreserving (orbitRight L g) μ μ) :
    Nonempty (MarkedLocalWitness J N z j chartLaw) := by
  obtain ⟨hm, μ, hσ, hc, hn, hi⟩ := hchart
  exact ⟨⟨L, hL, hm, μ, hσ, hc, hn, hi⟩⟩

end LocalWitness

section ActualFamily

variable {E I : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype I] [DecidableEq I]
  {S : Finset (FinitePlace E)} {stable : ∀ w ∈ S, conjugatePlace w ∈ S}
  [∀ o, StarRing (orbitCompletion S stable o)]
  [∀ o, MeasurableSpace (orbitCompletion S stable o)]
  [∀ o, MeasurableSpace (Matrix I I (orbitCompletion S stable o))ˣ]

variable {J : ∀ o, Matrix I I (orbitCompletion S stable o)} {N : ℕ}
  {z : I → ∀ o, orbitCompletion S stable o} {j : I}
  {chartLaw : ∀ o, Measure (topFibres J N o) → Prop}

variable (w : ∀ o, MarkedLocalWitness (J o) N (fun i => z i o) j (chartLaw o))

/-- The branch gauges supply precisely the simultaneous `hlocal` input
on the actual completion rings and a common marked pivot. -/
theorem markedFamily_hlocal :
    ∀ o, MeasurableSet (topPivotGood (J o) N j) ∧
      ∃ μ : Measure (topFibres J N o), SigmaFinite μ ∧ chartLaw o μ ∧
        μ (topPivotGood (J o) N j)ᶜ = 0 ∧
        ∀ g : topGroups J o, MeasurePreserving (orbitRight (w o).sectionData g) μ μ := by
  intro o
  exact ⟨(w o).pivotMeasurable, (w o).gauge, (w o).gaugeSigmaFinite, (w o).gaugeChart,
    (w o).pivotNull, (w o).gaugeInvariant⟩

variable [∀ o, ContinuousStar (orbitCompletion S stable o)]
  [∀ o, MeasurableMul₂ (topGroups J o)] [∀ o, MeasurableInv (topGroups J o)]
  [SecondCountableTopology (↥(semilocalStabilizer J z))]
  [BorelSpace (↥(semilocalStabilizer J z))]
  [MeasurableMul (↥(semilocalStabilizer J z))] [MeasurableInv (↥(semilocalStabilizer J z))]

/-- Apply the compact original floor to these selected branch gauges and the
original mass-one stabilizer measure. -/
abbrev markedFamily_floor (θ : Measure (semilocalStabilizer J z))
    [SigmaFinite θ] [θ.IsMulRightInvariant]
    (hθ : θ (completionIntegralStabilizer S stable J N z (fun o => (w o).sectionData)
      (fun o => (w o).inverseOrbit) (fun _ p => isCompact_placeIntegers p.val.val)) = 1) :=
  compactCompletionUnitPivotTopFloor S stable J N z j (fun o => (w o).sectionData)
    (fun o => (w o).inverseOrbit) θ hθ chartLaw (markedFamily_hlocal w)

end ActualFamily

end

#print axioms markedFrameGram_map
#print axioms markedOrbitLastVector_mem
#print axioms markedOrbitFrame_integral_iff
#print axioms markedFamily_hlocal
#print axioms markedFamily_floor

end Liu.Eq26TopFloor
