import Orbit29
open Finset
namespace Balance29
theorem pairBound (w : ℕ → ℤ) (u : ℕ) (hu : u ∈ U) :
    mass w ^ 2 ≤ 6 * (energy w + corr w u) := by
  let f := fun a => w a + w (a*u%36)
  have e : ∑ a ∈ U, f a = mass w + mass w := by
    unfold f
    rw [sum_add_distrib, perm w u hu]
    rfl
  have h : ∑ a ∈ U, f a ^ 2 = energy w + 2 * corr w u + energy w := by
    have p := perm (fun a => w a ^ 2) u hu
    unfold mass at p
    simp only [f,add_sq,sum_add_distrib,p]
    unfold energy corr
    rw [mul_sum]
    simp only [mul_assoc, Nat.mul_comm u]
  have b := sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℤ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,e,h,show U.card = 12 by decide] at b
  norm_num at b
  nlinarith
theorem invisible (w : ℕ → ℤ) (b : ℤ) :
    (∀ a u, (w a + b) - (w (a*u%36) + b) = w a - w (a*u%36)) ∧
      mass (fun a => w a + b) = mass w + 12*b := by
  constructor
  · intros; ring
  · simp [mass,sum_add_distrib,show U.card = 12 by decide]
#print axioms pairBound
#print axioms invisible
end Balance29
