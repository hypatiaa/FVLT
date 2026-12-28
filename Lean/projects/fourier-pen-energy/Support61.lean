import Mathlib
open Finset
namespace Support61
variable {ι : Type*} [DecidableEq ι]
def offset (s : Finset ι) (f : ι → ℂ) (c : ℂ) (i : ι) : ℂ :=
  if i ∈ s then f i + c else f i

theorem supported_test (s : Finset ι) (f w : ι → ℂ) (c : ℂ) :
    (∑ i ∈ s, w i * offset s f c i) =
    (∑ i ∈ s, w i * f i) + (∑ i ∈ s, w i) * c := by
  rw [sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  simp [offset, hi, mul_add]

theorem iff_blind (s : Finset ι) (f w : ι → ℂ) :
    (∀ c : ℂ, (∑ i ∈ s, w i * offset s f c i) = ∑ i ∈ s, w i * f i) ↔
    (∑ i ∈ s, w i) = 0 := by
  constructor
  · intro h
    simpa [supported_test] using h 1
  · intro h c
    rw [supported_test, h, zero_mul, add_zero]

omit [DecidableEq ι] in
theorem centered (s : Finset ι) (w : ι → ℂ) (hs : s.Nonempty) :
    (∑ i ∈ s, (w i - (∑ j ∈ s, w j) / (s.card : ℂ))) = 0 := by
  have hn : (s.card : ℂ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hn, sub_self]
end Support61
#print axioms Support61.iff_blind
#print axioms Support61.centered
