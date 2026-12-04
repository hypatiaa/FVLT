import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-! Exact Fock weights and the oscillator adjoint relation on occupation basis
vectors. The zero label carries weight one per quantum and energy zero. -/

open Finsupp
namespace FVLT.VirasoroHilbert

abbrev Occupation := ℕ →₀ ℕ

def occupationEnergy (a : Occupation) : ℕ := a.sum fun k n => k * n

def occupationWeight (a : Occupation) : ℕ := a.prod fun k n => (max 1 k) ^ n * n.factorial

theorem occupationEnergy_add (a b : Occupation) :
    occupationEnergy (a + b) = occupationEnergy a + occupationEnergy b :=
  Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)

theorem occupationEnergy_raise (a : Occupation) (j : ℕ) :
    occupationEnergy (a + single j 1) = occupationEnergy a + j := by
  rw [occupationEnergy_add]
  simp [occupationEnergy]

theorem occupationEnergy_lower (a : Occupation) (j : ℕ) (h : 0 < a j) :
    occupationEnergy (a - single j 1) + j = occupationEnergy a := by
  rw [← occupationEnergy_raise, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h)]

theorem occupationWeight_pos (a : Occupation) : 0 < occupationWeight a := by
  change 0 < ∏ j ∈ a.support, (max 1 j) ^ a j * (a j).factorial
  exact Finset.prod_pos fun j _ => Nat.mul_pos (pow_pos (by omega) _) (Nat.factorial_pos _)

theorem occupationWeight_raise (a : Occupation) (j : ℕ) :
    occupationWeight (a + single j 1) = max 1 j * (a j + 1) * occupationWeight a := by
  let f := fun (k n : ℕ) => (max 1 k) ^ n * n.factorial
  have hf (k : ℕ) : f k 0 = 1 := by simp [f]
  have herase : erase j (a + single j 1) = erase j a := by
    classical
    ext k
    by_cases h : k = j
    · subst k; simp
    · simp [h]
  change (a + single j 1).prod f = max 1 j * (a j + 1) * a.prod f
  rw [← Finsupp.mul_prod_erase' (a + single j 1) j f hf,
    ← Finsupp.mul_prod_erase' a j f hf, herase]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, f, pow_succ, Nat.factorial_succ]
  ring

/-- Weighted inner product of real occupation-basis vectors. The same formula
is the real diagonal of the complex Hermitian product. -/
def basisPair (a b : Occupation) : ℕ := if a = b then occupationWeight a else 0

/-- Multiplication by Xⱼ and j times differentiation are adjoint on the
weighted occupation basis. The formula includes the zero derivative case. -/
theorem oscillator_adjoint_basis (a b : Occupation) (j : ℕ) (hj : 0 < j) :
    basisPair (a + single j 1) b = (j * b j) * basisPair a (b - single j 1) := by
  by_cases hab : a + single j 1 = b
  · subst b
    have hs : a + single j 1 - single j 1 = a := add_tsub_cancel_right _ _
    simp [basisPair, hs, occupationWeight_raise, max_eq_right (by omega : 1 ≤ j)]
  · rw [basisPair, ite_eq_right hab]
    by_cases hb : b j = 0
    · simp [hb]
    · have hrestore : b - single j 1 + single j 1 = b :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
      have hne : a ≠ b - single j 1 := fun he => hab (he ▸ hrestore)
      simp [basisPair, hne]

end FVLT.VirasoroHilbert

#print axioms FVLT.VirasoroHilbert.occupationEnergy_raise
#print axioms FVLT.VirasoroHilbert.occupationEnergy_lower
#print axioms FVLT.VirasoroHilbert.occupationWeight_raise
#print axioms FVLT.VirasoroHilbert.oscillator_adjoint_basis
