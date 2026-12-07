import FVLTCoordinateTransport
import Desingularization.WeakFactorization.WallCharts.ToricLogCharts.BasisMonomials

/-! Realize the FVLT phase as the monomial homomorphism of an IAS toric-chart
datum, then transport the signed sum through the actual monomial projection. -/

namespace FVLT.ToricChartTransport

open DivisorAtlasV1
open Desingularization.WeakFactorization
open scoped BigOperators

universe u

/-- Transport the unit-valued monomial readout of any IAS chart over its
integer address lattice, carrying the coefficient of each row unchanged. -/
theorem finiteFourier_ias_monomial_change {k K : Type u} [Field k] [Field K]
    [Algebra k K] (chart : ToricChart k K)
    (change : (Fin chart.dim → ℤ) ≃+ (Fin chart.dim → ℤ))
    (terms : List ((Fin chart.dim → ℤ) × K)) :
    finiteFourier (· * ·) id (transportPhase change.symm chart.monomial)
        (transportTerms change terms) =
      finiteFourier (· * ·) id chart.monomial terms :=
  finiteFourier_transport (· * ·) id change change.symm change.symm_apply_apply
    chart.monomial terms

noncomputable def phaseUnitsHom {r : ℕ} (theta : Fin r → ℝ) :
    Multiplicative (Fin r → ℤ) →* ℂˣ where
  toFun m := Units.mk0 (phaseTurn (turn theta m.toAdd)) (phaseTurn_ne_zero _)
  map_one' := by
    apply Units.ext
    change phaseTurn (turn theta 0) = 1
    simp [turn, phaseTurn, FourierHelix.phase]
  map_mul' a b := by
    apply Units.ext
    change phaseTurn (turn theta (a.toAdd + b.toAdd)) =
      phaseTurn (turn theta a.toAdd) * phaseTurn (turn theta b.toAdd)
    rw [turn_add, phaseTurn_add]

/-- The IAS chart data with all seats polynomial and zero weight, equipped
with the FVLT unit-valued character. This construction uses the chart datum
without imposing auxiliary wall or smoothness hypotheses. -/
noncomputable def phaseChart {r : ℕ} (theta : Fin r → ℝ) : ToricChart ℂ ℂ where
  center := ⊥
  dim := r
  numBoundaryCoords := r
  numPolynomialCoords := r
  numBoundaryCoords_le := le_rfl
  hv := le_rfl
  coordWeight := 0
  monomialHom := phaseUnitsHom theta

theorem phaseChart_monomial {r : ℕ} (theta : Fin r → ℝ) (m : Fin r → ℤ) :
    (phaseChart theta).monomial m = phaseTurn (turn theta m) := rfl

/-- The IAS character law specialized to the FVLT phase on signed sums of
exponent vectors. The integers here multiply addresses. -/
theorem phaseChart_monomial_sum {r : ℕ} (theta : Fin r → ℝ)
    {ι : Type*} (rows : Finset ι) (c : ι → ℤ) (m : ι → Fin r → ℤ) :
    phaseTurn (turn theta (∑ i ∈ rows, c i • m i)) =
      ∏ i ∈ rows, phaseTurn (turn theta (m i)) ^ c i :=
  Desingularization.WeakFactorization.WallCharts.ToricLogCharts.monomial_sum
    (phaseChart theta) rows c m

/-- Exact complex Fourier transport using FVLT's actual encoded divisors
and the IAS chart's actual monomial readout on both sides. -/
theorem finiteFourier_in_ias_charts720 (theta : Fin 3 → ℝ)
    (terms : List (Divisor 720 × ℂ)) :
    finiteFourier (· * ·) id (phaseChart (shearPhase theta)).monomial
        (transportTerms shear (divisorTerms (by decide) primeSeat720 terms)) =
      finiteFourier (· * ·) id (phaseChart theta).monomial
        (divisorTerms (by decide) primeSeat720 terms) := by
  apply finiteFourier_transport_of_phase_eq
  intro m
  show phaseTurn (turn (shearPhase theta) (shear m)) = phaseTurn (turn theta m)
  rw [turn_shear]

#print axioms phaseChart_monomial_sum
#print axioms finiteFourier_ias_monomial_change
#print axioms finiteFourier_in_ias_charts720

end FVLT.ToricChartTransport
