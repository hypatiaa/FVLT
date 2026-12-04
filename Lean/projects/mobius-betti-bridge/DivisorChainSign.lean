import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic

namespace FVLT.DivisorChainSign
open ArithmeticFunction

/-- Signed strict chains from 1 to n with at most k edges. Appending
the final edge reverses sign. The zero-edge chain at 1 has weight +1. -/
noncomputable def chain (k : ℕ) : ℕ → ℤ :=
  Nat.rec (fun n => if n = 1 then 1 else 0)
    (fun _ prev n => if n = 1 then 1 else -∑ d ∈ n.properDivisors, prev d) k

theorem chain_eq_mu (k n : ℕ) (hn : 0 < n) (hk : n ≤ k) :
    chain k n = moebius n := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    by_cases h : n = 1
    · subst n; simp [chain]
    change (if n = 1 then 1 else -∑ d ∈ n.properDivisors, chain k d) = _
    simp only [h, ↓reduceIte]
    have hsum : (∑ d ∈ n.properDivisors, chain k d) = (∑ d ∈ n.properDivisors, moebius d) := by
      apply Finset.sum_congr rfl
      intro d hd
      exact ih d (Nat.pos_of_mem_divisors (Nat.properDivisors_subset_divisors hd))
        (by have := (Nat.mem_properDivisors.mp hd).2; omega)
    rw [hsum]
    have z : ∑ d ∈ n.divisors, moebius d = 0 := by
      rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply_ne h]
    rw [← Nat.cons_self_properDivisors hn.ne', Finset.sum_cons] at z
    omega

/-- Write the labels as gu and gv, with u,v coprime. On squarefree
support the common factor disappears from the sign, even when g>1. -/
theorem pair_chain (g u v : ℕ) (ha : Squarefree (g*u)) (hb : Squarefree (g*v))
    (huv : Nat.Coprime u v) :
    moebius (g*u) * moebius (g*v) = chain (u*v) (u*v) := by
  have hg := ha.squarefree_of_dvd (dvd_mul_right g u)
  have hu : u ≠ 0 := fun h => ha.ne_zero (by simp [h])
  have hv : v ≠ 0 := fun h => hb.ne_zero (by simp [h])
  rw [chain_eq_mu _ _ (Nat.mul_pos (Nat.pos_of_ne_zero hu) (Nat.pos_of_ne_zero hv)) le_rfl,
      isMultiplicative_moebius.map_mul_of_coprime (Nat.coprime_of_squarefree_mul ha),
      isMultiplicative_moebius.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hb),
      isMultiplicative_moebius.map_mul_of_coprime huv]
  calc
    _ = moebius g ^ 2 * (moebius u * moebius v) := by ring
    _ = _ := by rw [moebius_sq_eq_one_of_squarefree hg, one_mul]

/-- The two reduced labels are coprime by construction. Zero contributions
outside squarefree support must remain zero when the common gcd is removed. -/
theorem pair_chain_gcd (a b : ℕ) :
    moebius a * moebius b =
      if Squarefree a ∧ Squarefree b then
        let r := (a / a.gcd b) * (b / a.gcd b)
        chain r r
      else 0 := by
  split
  next h =>
    obtain ⟨ha,hb⟩ := h
    have A := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
    have B := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
    have H := pair_chain (a.gcd b) (a / a.gcd b) (b / a.gcd b)
      (A.symm ▸ ha) (B.symm ▸ hb) (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha.ne_zero)))
    rwa [A,B] at H
  next h =>
    by_cases ha : Squarefree a
    · rw [moebius_eq_zero_of_not_squarefree (fun hb => h ⟨ha,hb⟩), mul_zero]
    · rw [moebius_eq_zero_of_not_squarefree ha, zero_mul]

end FVLT.DivisorChainSign

#print axioms FVLT.DivisorChainSign.chain_eq_mu
#print axioms FVLT.DivisorChainSign.pair_chain
#print axioms FVLT.DivisorChainSign.pair_chain_gcd
