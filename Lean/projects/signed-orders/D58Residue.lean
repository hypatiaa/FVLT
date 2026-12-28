import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
open scoped Classical

namespace D58Residue

/-! ## 1. Exact Inclusion–Exclusion Euler Product Identity (Divisor Arithmetic at s = 0) -/

/-- Exact algebraic Euler-product expansion over any finite set of primes `S`:
`∏ p ∈ S, (1 - f p) = ∑ T ∈ S.powerset, (-1)^(#T) * ∏ p ∈ T, f p`.
This is the exact divisor identity canceling `∏_{p|W} (1 - p^(-s))` in the formal `s = 0` residue. -/
theorem euler_prod_eq_sum_powerset (S : Finset ℕ) (f : ℕ → ℝ) :
    ∏ p ∈ S, (1 - f p) = ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha, ih, powerset_insert, sum_union]
    · have himg : ∑ T ∈ S.powerset.image (insert a), (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p =
          -f a * ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p := by
        rw [sum_image, mul_sum]
        · refine sum_congr rfl (fun T hT => ?_)
          have haT : a ∉ T := fun h => ha (mem_powerset.mp hT h)
          rw [card_insert_of_notMem haT, prod_insert haT, pow_succ]
          ring
        · intro T₁ hT₁ T₂ hT₂ heq
          have ha1 : a ∉ T₁ := fun h => ha (mem_powerset.mp hT₁ h)
          have ha2 : a ∉ T₂ := fun h => ha (mem_powerset.mp hT₂ h)
          have h1 := congrArg (fun U => U.erase a) heq
          simpa [erase_insert ha1, erase_insert ha2] using h1
      rw [himg]
      ring
    · refine disjoint_left.mpr (fun T hT1 hT2 => ?_)
      obtain ⟨U, _, rfl⟩ := mem_image.mp hT2
      exact ha (mem_powerset.mp hT1 (mem_insert_self a U))

/-! ## 2. Zero Algebraic Saving from Opposite Centering & Exact Fluctuation-to-Mertens Bridge -/

/-- Subtracting any a-priori center `P` from `M_W` and subtracting its divisor echo `E` from
`Echo_W` leaves `(M_W - P) + (Echo_W - E) = M - (P + E)` identically. When `P + E = c`
(e.g. `c = -2` from `1 / ζ(0)`), centering contributes zero algebraic saving to `M`. -/
theorem divisor_center_zero_saving (M M_W Echo_W P E c : ℝ)
    (hrecon : M_W + Echo_W = M) (hcenter : P + E = c) :
    (M_W - P) + (Echo_W - E) = M - c := by
  linarith

/-- Rigorous limitation: if `M(X) = ∑_{d ∈ D} s(d) * M_W(X / d)` with `|s(d)| ≤ 1`,
`M_W(u) = P_W(u) + F_W(u)`, and `∑_{d ∈ D} s(d) * P_W(X / d) = c`, then
`|M(X) - c| ≤ ∑_{d ∈ D} |F_W(X / d)|`. Thus a uniform `O_ε(X^(1/2+ε))` bound on the
centered rough fluctuation `F_W` for ANY fixed wheel `W` immediately implies the same
bound on `M(X)`. -/
theorem fluctuation_bound_implies_M_bound (D : Finset ℕ) (s M_W P_W F_W : ℕ → ℝ) (M c : ℝ)
    (hs : ∀ d ∈ D, |s d| ≤ 1)
    (hsplit : ∀ d ∈ D, M_W d = P_W d + F_W d)
    (hrecon : M = ∑ d ∈ D, s d * M_W d)
    (hcenter : ∑ d ∈ D, s d * P_W d = c) :
    |M - c| ≤ ∑ d ∈ D, |F_W d| := by
  have hdiff : M - c = ∑ d ∈ D, s d * F_W d := by
    rw [hrecon, ← hcenter, ← sum_sub_distrib]
    refine sum_congr rfl (fun d hd => ?_)
    rw [hsplit d hd]
    ring
  rw [hdiff]
  calc |∑ d ∈ D, s d * F_W d|
      ≤ ∑ d ∈ D, |s d * F_W d| := abs_sum_le_sum_abs _ _
    _ = ∑ d ∈ D, |s d| * |F_W d| := sum_congr rfl (fun d _ => abs_mul _ _)
    _ ≤ ∑ d ∈ D, 1 * |F_W d| := sum_le_sum (fun d hd => mul_le_mul_of_nonneg_right (hs d hd) (abs_nonneg _))
    _ = ∑ d ∈ D, |F_W d| := sum_congr rfl (fun _ _ => one_mul _)

/-! ## 3. Fourier Instrument: Indexed Order Contributions vs. Zero-Frequency Sum -/

/-- For any finite band `B`, weight `w`, and order map `ord(n) = n / gcd(n, K)`,
the zero-frequency sum `∑_{n ∈ B} w n` equals the sum of indexed order contributions
`H_m = ∑_{n ∈ B, ord n = m} w n`. -/
theorem zero_freq_eq_sum_indexed_orders (B : Finset ℕ) (K : ℕ) (w : ℕ → ℝ) :
    ∑ n ∈ B, w n =
      ∑ m ∈ B.image (fun n => n / Nat.gcd n K),
        ∑ n ∈ B.filter (fun n => n / Nat.gcd n K = m), w n := by
  exact (Finset.sum_fiberwise_of_maps_to (fun n hn => mem_image_of_mem _ hn) w).symm

/-- Shifting indexed order contributions `H_m` by any zero-sum family `c_m` (`∑ c_m = 0`)
leaves the zero-frequency sum identically unchanged, formally separating indexed
contributions from the zero-frequency sum. -/
theorem indexed_centering_invariance (I : Finset ℕ) (H c : ℕ → ℝ) (hzero : ∑ m ∈ I, c m = 0) :
    ∑ m ∈ I, (H m - c m) = ∑ m ∈ I, H m := by
  rw [sum_sub_distrib, hzero, sub_zero]

end D58Residue
