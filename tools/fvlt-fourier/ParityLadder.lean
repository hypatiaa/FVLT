import Mathlib.Tactic.NoncommRing
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace FVLT.ParityLadder

/-- A contains the coupling scalar. P acts by +1 on even energies and -1 on odd. -/
theorem recover_two {R : Type*} [Ring R] (P A : R)
    (hp : P * P = 1) (ha : P * A + A * P = 0) :
    (P + A)^2 - 1 = A^2 := by
  calc
    _ = P * P - 1 + (P * A + A * P) + A^2 := by noncomm_ring
    _ = _ := by rw [hp, ha]; simp

theorem even_selector {R : Type*} [Ring R] (P A : R)
    (hp : P * P = 1) (ha : P * A + A * P = 0) :
    ((P + A)^2 - 1)^2 * (1 + (P + A)) =
      A^4 * (1 + P) + A^5 := by
  rw [recover_two P A hp ha]
  noncomm_ring

theorem odd_selector {R : Type*} [Ring R] (P A : R)
    (hp : P * P = 1) (ha : P * A + A * P = 0) :
    ((P + A)^2 - 1)^2 * (1 - (P + A)) =
      A^4 * (1 - P) - A^5 := by
  rw [recover_two P A hp ha]
  noncomm_ring

/-- In output coordinates, a backward step reads the next input coordinate.
The weights may vanish at a boundary or contain the FVLT normalization. -/
def shift (w v : ℕ → ℚ) (j : ℕ) : ℚ := w (j+1) * v (j+1)

def tag (v : ℕ → ℚ) (j : ℕ) : ℚ := (-1 : ℚ)^j * v j

theorem tag_involutive (v : ℕ → ℚ) : tag (tag v) = v := by
  funext j
  simp only [tag, ← mul_assoc, ← mul_pow]
  simp

theorem adjacent_anticommutes (w v : ℕ → ℚ) :
    tag (shift w v) + shift w (tag v) = 0 := by
  funext j
  simp only [Pi.add_apply, Pi.zero_apply, tag, shift, pow_succ]
  ring

/-- Four steps see each coupling twice, irrespective of the starting parity. -/
theorem four_step_weight (c w v : ℕ → ℚ) (h : ∀ j, c (j+2) = c j) (j : ℕ) :
    ((shift (c*w))^[4] v) j =
      (c (j+1) * c (j+2))^2 * ((shift w)^[4] v) j := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, shift, Pi.mul_apply]
  rw [show c (j+1+1+1+1) = c (j+2) from h (j+2),
      show c (j+1+1+1) = c (j+1) from h (j+1)]
  ring

/-- The squared leakage of a single normalized column is at most M²/4
when its coupling has magnitude at most M and its five-step weight is ≤ 1. -/
theorem column_error_limit (c M b : ℚ) (hc : c^2 ≤ M^2) (hb : b^2 ≤ 1) :
    (c*b/2)^2 ≤ (M/2)^2 := by
  calc
    (c*b/2)^2 = c^2 * b^2 / 4 := by ring
    _ ≤ c^2 * 1 / 4 := by gcongr
    _ ≤ M^2 / 4 := by simpa using div_le_div_of_nonneg_right hc (by norm_num : (0:ℚ) ≤ 4)
    _ = _ := by ring

/-- Three paths of length three drop four energies: 112, 121 and 211.
The two-step weights here are their limiting value 1. -/
def dropFourCube (c0 c1 c2 c3 : ℚ) := c0*c1 + c0*c3 + c2*c3

theorem four_cycle_contrast (a b : ℚ) :
    dropFourCube a (-b) (-a) b = -(a*b) ∧
    dropFourCube b a (-b) (-a) = a*b ∧
    dropFourCube (-a) b a (-b) = -(a*b) ∧
    dropFourCube (-b) (-a) b a = a*b := by
  unfold dropFourCube
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- A top seed generates the entire finite ladder when the diagonal can be
subtracted and every adjacent lowering coefficient is nonzero. -/
theorem finite_ladder_reach {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (M : Submodule K V) (stable : ∀ v ∈ M, T v ∈ M)
    (v : ℕ → V) (a b : ℕ → K) (h : ℕ) (seed : v h ∈ M)
    (step : ∀ j < h, T (v (j+1)) = a j • v (j+1) + b j • v j)
    (hb : ∀ j < h, b j ≠ 0) : ∀ j ≤ h, v j ∈ M := by
  have descend : ∀ d ≤ h, v (h-d) ∈ M := by
    intro d
    induction d with
    | zero => simpa using fun (_ : 0 ≤ h) => seed
    | succ d ih =>
      intro hd
      let j := h - (d+1)
      have hj : j < h := by dsimp [j]; omega
      have he : j+1 = h-d := by dsimp [j]; omega
      have prev : v (j+1) ∈ M := he ▸ ih (by omega)
      have hx := M.sub_mem (stable _ prev) (M.smul_mem (a j) prev)
      rw [step j hj, add_sub_cancel_left] at hx
      have hy := M.smul_mem ((b j)⁻¹) hx
      simpa [smul_smul, hb j hj] using hy
  intro j hj
  simpa [Nat.sub_sub_self hj] using descend (h-j) (Nat.sub_le _ _)

#print axioms tag_involutive
#print axioms adjacent_anticommutes
#print axioms four_step_weight
#print axioms column_error_limit
#print axioms four_cycle_contrast
#print axioms recover_two
#print axioms even_selector
#print axioms odd_selector
#print axioms finite_ladder_reach
end FVLT.ParityLadder
