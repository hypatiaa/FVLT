import SignedLift
open Finset WindCap.Family WindCap.Gram
namespace Ledger
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
variable (p : I → Packet) (g : ℕ → ℕ) (e : Pairing (fold p g))
def rawGrid (p : I → Packet) (g : ℕ → ℕ) (n : ℕ) : Blocks n :=
  fun i j => S (fold p g) j.val i
def keptGrid (n : ℕ) : Blocks n :=
  fun i j => survivor p g e j.val i
theorem grid (n : ℕ) : rawGrid p g n = keptGrid p g e n := by
  funext i j
  unfold rawGrid keptGrid
  rw [pairedZero (fold p g) e]; rfl
theorem transfer (b c : Blocks n) :
    W (rawGrid p g n) b c = W (keptGrid p g e n) b c ∧
    W (rawGrid p g n) 0 0 = W (keptGrid p g e n) 0 0 ∧
    Y (rawGrid p g n) b c = Y (keptGrid p g e n) b c := by
  rw [grid p g e n]; simp
theorem budget (b c : Blocks n) (x : ℤ)
    (h : 10 * W (keptGrid p g e n) 0 0 + 15 * W 0 b c ≤ 6*x) :
    Y (rawGrid p g n) b c ≤ x := by
  rw [grid p g e n]
  exact payPool _ _ _ _ h
theorem globalOnly (a a' b c : Blocks n) (h : ∀ i, total a i = total a' i) :
    Y a b c = Y a' b c := by simp only [Y, h]
theorem twoBlocks (m : ℤ) :
    m + (-m) = 0 ∧ (|m| + |-m|)^2 = 4*m^2 := by
  refine ⟨by simp, ?_⟩
  rw [abs_neg, ← sq_abs m]; ring
theorem costAlone (C : ℤ) (r : ℤ) (hr : 0 < r) (h : C < r) :
    C * (4*r) < (33*r)^2 := by
  nlinarith [mul_lt_mul_of_pos_right h hr]
#print axioms grid
#print axioms transfer
#print axioms budget
#print axioms globalOnly
#print axioms twoBlocks
#print axioms costAlone
end Ledger
