import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite vacuum contractions

These rational scalars record the double contraction for an oscillator pair of
total positive index `m`. The index `j = 0` contributes zero, so `range m`
implements the sum over `1 ≤ j < m`. The coprime contraction tests both
positive oscillator indices against `N`. The scalar calculation does not
construct operators or assert a commutator identity.
-/

namespace FVLT.VirasoroReadout

/-- The ambient scalar with all oscillator pairs included. -/
def ambientVacuum (m : ℕ) : ℚ :=
  (∑ j ∈ Finset.range m, (j : ℚ) * ((m : ℚ) - j)) / 2

/-- The scalar obtained by keeping pairs whose two oscillator indices are
coprime to `N`. -/
def coprimeVacuum (N m : ℕ) : ℚ :=
  (∑ j ∈ Finset.range m,
    if Nat.Coprime j N ∧ Nat.Coprime (m - j) N then
      (j : ℚ) * ((m : ℚ) - j)
    else 0) / 2

private theorem sum_pair_weight (m : ℚ) (k : ℕ) :
    (∑ j ∈ Finset.range k, (j : ℚ) * (m - j)) =
      (k : ℚ) * ((k : ℚ) - 1) * (3 * m - 2 * (k : ℚ) + 1) / 6 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

theorem ambientVacuum_eq (m : ℕ) :
    ambientVacuum m = ((m : ℚ) ^ 3 - m) / 12 := by
  rw [ambientVacuum, sum_pair_weight]
  ring

private theorem odd_of_coprime_even {N j : ℕ} (hN : Even N)
    (hj : Nat.Coprime j N) : Odd j := by
  rw [← Nat.not_even_iff_odd]
  intro heven
  have hd := Nat.eq_one_of_dvd_coprimes hj
    (even_iff_two_dvd.mp heven) (even_iff_two_dvd.mp hN)
  omega

/-- Retained pairs have even total index at every even modulus. -/
theorem coprime_pair_even {N m j : ℕ} (hN : Even N) (hj : j ≤ m)
    (ha : Nat.Coprime j N) (hb : Nat.Coprime (m - j) N) : Even m := by
  have h := (odd_of_coprime_even hN ha).add_odd (odd_of_coprime_even hN hb)
  rwa [Nat.add_sub_of_le hj] at h

theorem coprimeVacuum_eq_zero_of_odd {N m : ℕ} (hN : Even N) (hm : Odd m) :
    coprimeVacuum N m = 0 := by
  rw [coprimeVacuum]
  have hsum : (∑ j ∈ Finset.range m,
      if Nat.Coprime j N ∧ Nat.Coprime (m - j) N then
        (j : ℚ) * ((m : ℚ) - j)
      else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjm := Nat.le_of_lt (Finset.mem_range.mp hj)
    have hpair : ¬ (Nat.Coprime j N ∧ Nat.Coprime (m - j) N) :=
      fun h => (Nat.not_even_iff_odd.mpr hm) (coprime_pair_even hN hjm h.1 h.2)
    simp [hpair]
  rw [hsum, zero_div]

theorem coprimeVacuum_two (N : ℕ) : coprimeVacuum N 2 = 1 / 2 := by
  norm_num [coprimeVacuum, Finset.sum_range_succ]

theorem coprimeVacuum_720_two : coprimeVacuum 720 2 = 1 / 2 :=
  coprimeVacuum_two 720

theorem coprimeVacuum_720_three : coprimeVacuum 720 3 = 0 :=
  coprimeVacuum_eq_zero_of_odd (by decide) (by decide)

theorem coprimeVacuum_720_eight : coprimeVacuum 720 8 = 7 := by
  norm_num [coprimeVacuum, Finset.sum_range_succ, Nat.Coprime]

/-- At every even modulus, the same rational `c` cannot give the ambient
cubic shape for all filtered vacuum contractions. -/
theorem no_uniform_coprime_charge {N : ℕ} (hN : Even N) :
    ¬ ∃ c : ℚ, ∀ m : ℕ, coprimeVacuum N m = c * (((m : ℚ) ^ 3 - m) / 12) := by
  rintro ⟨c, hc⟩
  have htwo := hc 2
  have hthree := hc 3
  rw [coprimeVacuum_two] at htwo
  rw [coprimeVacuum_eq_zero_of_odd hN (by decide : Odd 3)] at hthree
  norm_num at htwo hthree
  linarith

end FVLT.VirasoroReadout
