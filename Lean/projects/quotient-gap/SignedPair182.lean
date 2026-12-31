import OneProduct
open Finset
namespace SignedPair
def form (s : Finset ℕ) (K : ℕ → ℕ → ℤ) (p q : ℕ → ℤ) :=
  ∑ x ∈ s, ∑ y ∈ s, K x y * p x * q y
theorem expand (s : Finset ℕ) (K : ℕ → ℕ → ℤ) (f t c : ℕ → ℤ)
    (sym : ∀ x y, K x y = K y x) (h : ∀ x ∈ s, f x = t x - c x) :
    form s K f f = form s K t t - 2 * form s K t c + form s K c c := by
  have swap : form s K c t = form s K t c := by
    unfold form
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [sym y x]
    ring
  have mix : 2 * form s K t c = form s K t c + form s K c t := by rw [swap, two_mul]
  rw [mix]
  unfold form
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  rw [h x hx,h y hy]
  ring
end SignedPair
#print axioms SignedPair.expand

namespace SignedPair
theorem adjacent (x y E h : ℝ) (hp : |x*y| ≤ E) (hs : |x-y| ≤ h) :
    (x+y)^2 ≤ 4*E + h^2 := by
  have he := (le_abs_self (x*y)).trans hp
  have hd : (x-y)^2 ≤ h^2 := by
    rw [← sq_abs (x-y)]
    exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  nlinarith
end SignedPair
#print axioms SignedPair.adjacent
