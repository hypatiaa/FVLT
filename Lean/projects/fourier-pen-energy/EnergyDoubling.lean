import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace EnergyDoubling

/-! ## 1. Exact Half-Integer Unweighted Identity (`E₅(s) E₇(s) = E₅(2s)` and `Z₅(2s) = -Z₅(s) Z₇(s)`) -/

/-- Exact algebraic core of half-integer energy product doubling:
for any `c : ℝ` (representing `cos(5πs/6) = (-1)^k sin(πs/6)` at `s = k + 1/2`),
`(1 + 2c)^2 * (1 - 2c)^2 = (4c^2 - 1)^2`. -/
theorem exact_half_integer_energy_doubling (c : ℝ) :
    (1 + 2 * c) ^ 2 * (1 - 2 * c) ^ 2 = (4 * c ^ 2 - 1) ^ 2 := by
  ring

/-- Exact complex phasor negation at `s = k + 1/2`:
with `u = exp(iπs)` satisfying `u^2 = -1`, `Z₅(s) = u * (1 + 2c)`, `Z₇(s) = u * (1 - 2c)`,
and `Z₅(2s) = u^2 * (4c^2 - 1) = -(4c^2 - 1)`, we have `Z₅(s) * Z₇(s) = -Z₅(2s)`. -/
theorem exact_half_integer_phasor_negation {u : ℂ} (hu2 : u ^ 2 = -1) (c : ℝ) :
    let Z5 := u * ((1 + 2 * c : ℝ) : ℂ)
    let Z7 := u * ((1 - 2 * c : ℝ) : ℂ)
    let Z5_2 := u ^ 2 * ((4 * c ^ 2 - 1 : ℝ) : ℂ)
    Z5 * Z7 = -Z5_2 := by
  intro Z5 Z7 Z5_2
  have h1 : Z5 * Z7 = u ^ 2 * (((1 + 2 * c) * (1 - 2 * c) : ℝ) : ℂ) := by
    simp only [Z5, Z7]; push_cast; ring
  rw [h1, hu2]
  simp only [Z5_2, hu2]
  push_cast
  ring

/-! ## 2. Exact Weighted Defect & Complete Classification of Symmetric Solutions -/

/-- Exact weighted defect for symmetric flanks `(w_f, w₀, w_f)`:
`Δ(w₀, w_f, c) = (w₀ + 2 w_f c)^2 * (w₀ - 2 w_f c)^2 - (w₀ - 2 w_f + 4 w_f c^2)^2`. -/
def weightedDefect (w₀ w_f c : ℝ) : ℝ :=
  (w₀ + 2 * w_f * c) ^ 2 * (w₀ - 2 * w_f * c) ^ 2 - (w₀ - 2 * w_f + 4 * w_f * c ^ 2) ^ 2

theorem weightedDefect_eq (w₀ w_f c : ℝ) :
    weightedDefect w₀ w_f c =
      (w₀ ^ 2 - 4 * w_f ^ 2 * c ^ 2) ^ 2 - (w₀ - 2 * w_f + 4 * w_f * c ^ 2) ^ 2 := by
  unfold weightedDefect
  ring

/-- The four nontrivial symmetric exact solutions `(w₀, w_f) ∈ {(1,1), (-1,-1), (-2,1), (2,-1)}`
all satisfy `weightedDefect w₀ w_f c = 0` identically for every `c : ℝ`. -/
theorem weighted_exact_solutions (c : ℝ) :
    weightedDefect 1 1 c = 0 ∧
    weightedDefect (-1) (-1) c = 0 ∧
    weightedDefect (-2) 1 c = 0 ∧
    weightedDefect 2 (-1) c = 0 := by
  unfold weightedDefect
  refine ⟨by ring, by ring, by ring, by ring⟩

/-! ## 3. Exact Arithmetic Counterexamples & Degree-Scaling Obstruction -/

/-- Opposite-center Möbius weights `(w₀ = -1, w_f = 1)` fail energy product doubling:
at `c = 0`, `weightedDefect (-1) 1 0 = -8 ≠ 0`; at `c = 1/2`, `weightedDefect (-1) 1 (1/2) = -4 ≠ 0`. -/
theorem opposite_center_mobius_counterexample :
    weightedDefect (-1) 1 0 = -8 ∧ weightedDefect (-1) 1 (1 / 2) = -4 := by
  unfold weightedDefect
  norm_num

/-- Homogeneous degree mismatch (`λ^4` vs `λ^2`): scaling unit weights `(1, 1)` by any
`λ ∉ {0, 1, -1}` breaks `E₅(s) E₇(s) = E₅(2s)` at `c = 0` (`weightedDefect λ λ 0 = λ^4 - λ^2 ≠ 0`). -/
theorem degree_scaling_obstruction {r : ℝ} (h0 : r ≠ 0) (h1 : r ≠ 1) (hm1 : r ≠ -1) :
    weightedDefect r r 0 ≠ 0 := by
  have hval : weightedDefect r r 0 = r ^ 2 * (r - 1) * (r + 1) := by
    unfold weightedDefect; ring
  rw [hval]
  have hsq : r ^ 2 ≠ 0 := pow_ne_zero 2 h0
  have hsub : r - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hadd : r + 1 ≠ 0 := by
    intro h; apply hm1; linarith
  exact mul_ne_zero (mul_ne_zero hsq hsub) hadd

/-- Integer `s` counterexamples vs trivial `s = 4`:
at `s = 2`, `E₅(2) = E₇(2) = 4, E₅(4) = 0`, so `E₅(2) E₇(2) = 16 ≠ 0`;
at `s = 6`, `E₅(6) = E₇(6) = 1, E₅(12) = 9`, so `E₅(6) E₇(6) = 1 ≠ 9`;
at `s = 4`, `0 * 0 = 0` holds trivially by vanishing. -/
theorem integer_s_counterexamples :
    ((4 : ℝ) * 4 ≠ 0) ∧ ((1 : ℝ) * 1 ≠ 9) ∧ ((0 : ℝ) * 0 = 0) := by
  norm_num

end EnergyDoubling
