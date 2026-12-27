import Block49
open Finset
namespace Second49
variable {ι κ : Type} (s : Finset ι) (t : Finset κ)
-- P primes, H medium times tail, U two medium primes in a physical block.
-- The H-H rows have two tail factors and the P-U rows only one.
theorem count (P H U : ℝ) :
    P*(P-1) - 2*P*H + H*(H-1) - 2*P*U =
      (H-P)^2 - (P+H+2*P*U) := by ring
theorem lower (P H U : ι → ℝ) (v : κ → ℝ)
    (placed : 2*(∑ j ∈ t, v j) =
      ∑ i ∈ s, (P i*(P i-1) - 2*P i*H i + H i*(H i-1) - 2*P i*U i))
    (d : ℝ) (hd : 0 ≤ d) (hs : 0 < s.card)
    (many : (s.card:ℝ)*(2*d + ∑ i ∈ s, (P i + H i + 2*P i*U i)) ≤
      (∑ i ∈ s, (H i-P i))^2) :
    d^2 ≤ (t.card:ℝ)*∑ j ∈ t, (v j)^2 := by
  simp_rw [count] at placed
  rw [sum_sub_distrib] at placed
  have he := many.trans (Excess49.sq_mass s (fun i => H i - P i))
  have h := le_of_mul_le_mul_left he (by exact_mod_cast hs : (0:ℝ) < s.card)
  exact (pow_le_pow_left₀ hd (by linarith : d ≤ ∑ j ∈ t, v j) 2).trans (Excess49.sq_mass t v)
#print axioms count
#print axioms lower
end Second49
