import Mathlib.Algebra.Order.Star.Real
import RouteWeights
import Mathlib.LinearAlgebra.Matrix.PosDef
namespace Gram900
open RoutePhase Matrix
noncomputable section
def gram (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := vecMulVec ![a,-b] ![a,-b]
theorem psd (a b : ℝ) : (gram a b).PosSemidef := by
  simpa [gram] using Matrix.posSemidef_vecMulVec_self_star (![a,-b] : Fin 2 → ℝ)
theorem entries (a b : ℝ) :
    gram a b 0 0 = a^2 ∧ gram a b 1 1 = b^2 ∧
    gram a b 0 1 = -a*b ∧ gram a b 1 0 = -a*b := by
  simp [gram,Matrix.vecMulVec,pow_two,mul_comm]
theorem lift (L R : ℝ) : (L+R)^2 = L^2+R^2+2*L*R := by ring
theorem pair (a b : ℝ) : (a-b)^2 = a^2+b^2-2*a*b := by ring
def total (w : ℕ → ℝ) := (lows.map fun t => -2*w t*w (t+450)).sum
def diagonal (w : ℕ → ℝ) := (lows.map fun t => (w t)^2+(w (t+450))^2).sum
def remaining (w : ℕ → ℝ) := (lows.map fun t => (w t-w (t+450))^2).sum
theorem accounting (w : ℕ → ℝ) : remaining w = diagonal w + total w := by
  simp [remaining,diagonal,total,lows];ring
def byGcd (f : ℕ → ℝ) (t : ℕ) := f (Nat.gcd t 900)
theorem gcdTotal (f : ℕ → ℝ) :
    total (byGcd f) = -2*(3*(f 1)^2 + 2*(f 3)^2 + f 4*f 2) := by
  change -2*f 4*f 2 + (-2*f 1*f 1 + (-2*f 1*f 1 + (-2*f 3*f 3 +
    (-2*f 1*f 1 + (-2*f 3*f 3 + 0))))) = _
  ring
theorem gcdResidual (f : ℕ → ℝ) : remaining (byGcd f) = (f 4 - f 2)^2 := by
  change (f 4-f 2)^2 + ((f 1-f 1)^2 + ((f 1-f 1)^2 + ((f 3-f 3)^2 +
    ((f 1-f 1)^2 + ((f 3-f 3)^2 + 0))))) = _
  ring
theorem forced (f : ℕ → ℝ) (a : 1 ≤ |f 1|) (b : 1 ≤ |f 3|)
    (c : |f 4| ≤ 2) (d : |f 2| ≤ 2) : total (byGcd f) ≤ -2 := by
  rw [gcdTotal]
  have e : |f 4*f 2| ≤ 4 := by rw [abs_mul];nlinarith [abs_nonneg (f 2)]
  nlinarith [neg_le_abs (f 4*f 2),sq_abs (f 1),sq_abs (f 3)]
def g (m : ℝ) (n : ℕ) := if n=4 then m else if n=2 then -m else 1
theorem sharp : total (byGcd (g 2)) = -2 ∧ total (byGcd (g 3)) = 8 := by
  norm_num [gcdTotal,g]
def flip (t : ℕ) : ℝ := if t < 450 then 1 else -1
theorem opposite : (∀ t, (flip t)^2 = (1:ℝ)^2) ∧ total flip = 12 ∧
    total (fun _ => 1) = -12 := by
  refine ⟨fun t => ?_,?_,?_⟩
  · unfold flip;split <;>norm_num
  all_goals norm_num [total,flip,lows]
#print axioms psd
#print axioms forced
#print axioms opposite
#print axioms RoutePhase.signed_remainder
end
end Gram900
