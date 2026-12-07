import FVLTDivisorAtlasV1
import FourierHelix
import ChartTransport
import Mathlib.Algebra.BigOperators.Fin

/-!
Transport the actual FVLT divisor address, retaining the FourierHelix phase
convention. Angles in this file are measured in turns, so the FVLT pi-angle
phasor receives twice each turn.
-/

namespace FVLT.ToricChartTransport

open DivisorAtlasV1
open scoped BigOperators

/-- Read the indicated prime seats from the locked divisor-atlas encoding. -/
def divisorAddress {N r : ℕ} (hN : N ≠ 0) (seat : Fin r → ℕ) (d : Divisor N) :
    Fin r → ℤ :=
  fun i => ((encode hN d).val (seat i) : ℤ)

def primeSeat720 (i : Fin 3) : ℕ :=
  if i = 0 then 2 else if i = 1 then 3 else 5

def shear (m : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun i => m i + if i = 0 then m 1 else 0

def unshear (m : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun i => m i - if i = 0 then m 1 else 0

def shearPhase (theta : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => theta i - if i = 1 then theta 0 else 0

theorem unshear_shear (m : Fin 3 → ℤ) : unshear (shear m) = m := by
  funext i
  by_cases hi : i = 0
  · subst i
    simp [unshear, shear]
  · simp [unshear, shear, hi]

def turn {r : ℕ} (theta : Fin r → ℝ) (m : Fin r → ℤ) : ℝ :=
  ∑ i, (m i : ℝ) * theta i

theorem turn_add {r : ℕ} (theta : Fin r → ℝ) (a b : Fin r → ℤ) :
    turn theta (a + b) = turn theta a + turn theta b := by
  simp only [turn, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem turn_shear (theta : Fin 3 → ℝ) (m : Fin 3 → ℤ) :
    turn (shearPhase theta) (shear m) = turn theta m := by
  simp [turn, Fin.sum_univ_three, shearPhase, shear]
  ring

noncomputable def phaseTurn (t : ℝ) : ℂ := FourierHelix.phase (2 * t)

theorem phaseTurn_add (a b : ℝ) : phaseTurn (a + b) = phaseTurn a * phaseTurn b := by
  unfold phaseTurn
  rw [mul_add, FourierHelix.phase_add]

theorem phaseTurn_ne_zero (a : ℝ) : phaseTurn a ≠ 0 := by
  unfold phaseTurn FourierHelix.phase
  exact Complex.exp_ne_zero _

def divisorTerms {N r : ℕ} (hN : N ≠ 0) (seat : Fin r → ℕ)
    (terms : List (Divisor N × ℂ)) : List ((Fin r → ℤ) × ℂ) :=
  transportTerms (divisorAddress hN seat) terms

/-- The exact character sum survives every invertible integral change of the
chosen FVLT prime coordinates. -/
theorem finiteFourier_fvlt_change {N r : ℕ} (hN : N ≠ 0) (seat : Fin r → ℕ)
    (change : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (theta : Fin r → ℝ)
    (terms : List (Divisor N × ℂ)) :
    finiteFourier (· * ·) phaseTurn (transportPhase change.symm (turn theta))
        (transportTerms change (divisorTerms hN seat terms)) =
      finiteFourier (· * ·) phaseTurn (turn theta) (divisorTerms hN seat terms) :=
  finiteFourier_transport (· * ·) phaseTurn change change.symm
    change.symm_apply_apply (turn theta) _

theorem finiteFourier_fvlt720 (theta : Fin 3 → ℝ) (terms : List (Divisor 720 × ℂ)) :
    finiteFourier (· * ·) phaseTurn (turn (shearPhase theta))
        (transportTerms shear (divisorTerms (by decide) primeSeat720 terms)) =
      finiteFourier (· * ·) phaseTurn (turn theta)
        (divisorTerms (by decide) primeSeat720 terms) :=
  finiteFourier_transport_of_phase_eq (· * ·) phaseTurn shear (turn theta)
    (turn (shearPhase theta)) (turn_shear theta) _

#print axioms finiteFourier_fvlt_change
#print axioms finiteFourier_fvlt720

end FVLT.ToricChartTransport
