module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

class RealValuedLattice (L : Type*) [Lattice L] where
  val : L → ℝ
  val_sup_add_val_inf : ∀ a b, val (a ⊔ b) + val (a ⊓ b) = val a + val b
  strict : StrictMono val
  up : ∀ a : ℕ → L, Monotone a → BddAbove (Set.range fun n => val (a n)) →
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))
  down : ∀ a : ℕ → L, Antitone a → BddBelow (Set.range fun n => val (a n)) →
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))
export RealValuedLattice (val)

namespace RealValuedLattice
variable {L : Type*} [Lattice L] [RealValuedLattice L]
def rel (a b : L) : ℝ := val a - val (a ⊓ b)
def rankDistance (a b : L) : ℝ := val (a ⊔ b) - val (a ⊓ b)
end RealValuedLattice

class CompleteRankLattice (L : Type*) extends CompleteLattice L, RealValuedLattice L where
  val_bot : val (⊥ : L) = 0
def totalRank (L : Type*) [CompleteRankLattice L] : ℝ := val (⊤ : L)

class ShiftLattice (L : Type*) [Lattice L] extends RealValuedLattice L where
  rank : ℝ
  shift : ℝ → L ≃o L
  shift_add : ∀ s t a, shift (s + t) a = shift s (shift t a)
  val_shift : ∀ s a, val (shift s a) = val a + s * rank
  base : L
  val_base : val base = 0
  base_le_shift : ∀ s, 0 ≤ s → base ≤ shift s base

end ArithmeticProofFramework
