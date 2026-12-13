import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Encodable
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.SetTheory.Cardinal.Continuum

/-! Cardinalities of the prime-coordinate spaces. No transcendence assumptions. -/
open Cardinal
namespace FVLT.PrimeBoundary

abbrev Sparse := Nat.Primes →₀ ℚ
abbrev ProductSpace := Nat.Primes → ℚ
abbrev Cube := Nat.Primes → Bool

theorem sparse_card : #Sparse = ℵ₀ := by
  rw [Sparse, mk_finsupp_of_infinite, mk_eq_aleph0 Nat.Primes, mk_eq_aleph0 ℚ, max_self]

theorem product_card : #ProductSpace = 𝔠 := by
  rw [ProductSpace, mk_arrow, lift_id, lift_id, mk_eq_aleph0 Nat.Primes,
    mk_eq_aleph0 ℚ, aleph0_power_aleph0]

theorem cube_card : #Cube = 𝔠 := by
  rw [Cube, mk_arrow, lift_id, lift_id, mk_bool, mk_eq_aleph0 Nat.Primes, two_power_aleph0]

theorem subsets_card : #(Set Nat.Primes) = 𝔠 := by
  rw [mk_set, mk_eq_aleph0 Nat.Primes, two_power_aleph0]

theorem strict_jump : #Sparse < #ProductSpace := by
  rw [sparse_card, product_card]
  exact aleph0_lt_continuum

/-- Identifying the upper cardinal with aleph one is exactly CH. -/
theorem product_aleph_one_iff : #ProductSpace = ℵ₁ ↔ (𝔠 : Cardinal.{0}) = ℵ₁ := by
  rw [product_card]

end FVLT.PrimeBoundary
#print axioms FVLT.PrimeBoundary.sparse_card
#print axioms FVLT.PrimeBoundary.product_card
#print axioms FVLT.PrimeBoundary.cube_card
#print axioms FVLT.PrimeBoundary.subsets_card
#print axioms FVLT.PrimeBoundary.strict_jump
#print axioms FVLT.PrimeBoundary.product_aleph_one_iff
