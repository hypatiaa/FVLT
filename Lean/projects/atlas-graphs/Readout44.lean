import PolyParity
open PrimePairSwap PolyParity
namespace Readout44
noncomputable section
def shift (i : ℕ) (P : ℝ → ℝ) (z : ℝ) := (z^2)^i * P z
def reflect (P : ℝ → ℝ) (z : ℝ) := P (-z)
def readPair (P : ℝ → ℝ) := (P 1, P (-1))

theorem powers (i j : ℕ) (P : ℝ → ℝ) : shift i (shift j P) = shift (i+j) P := by
  funext z
  simp [shift,pow_add,mul_assoc]
theorem independent (i : ℕ) (P : ℝ → ℝ) :
    reflect (shift i P) = shift i (reflect P) := by
  funext z
  simp [reflect,shift]
theorem forget (i : ℕ) (P : ℝ → ℝ) : readPair (shift i P) = readPair P := by
  simp [readPair,shift]
theorem recover (P : ℝ → ℝ) (hp : P 2 ≠ 0) (i j : ℕ)
    (h : shift i P 2 = shift j P 2) : i = j := by
  apply (pow_right_strictMono₀ (show (1 : ℝ) < 2^2 by norm_num)).injective
  exact mul_right_cancel₀ hp h
theorem sameEndpoints (χ : QuadChar) (X i : ℕ) :
    readPair (shift i (Ppoly χ X)) = (Vchi χ X, Ppoly χ X (-1)) ∧
    readPair (reflect (shift i (Ppoly χ X))) = (Ppoly χ X (-1), Vchi χ X) := by
  rw [independent,forget,forget]
  simp [readPair,reflect,Ppoly_one]
#print axioms powers
#print axioms independent
#print axioms forget
#print axioms recover
#print axioms sameEndpoints
end
end Readout44
