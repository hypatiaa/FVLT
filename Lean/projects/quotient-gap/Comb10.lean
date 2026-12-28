import Mathlib

namespace Comb10

theorem drain_criterion {ι : Type} (S : Finset ι) (a b : ι → ℝ) (K : ℝ) :
    (∑ i ∈ S, (a i - b i)^2) ≤ K ↔
    (∑ i ∈ S, ((a i)^2 + (b i)^2)) - K ≤ 2 * ∑ i ∈ S, a i * b i := by
  have h : (∑ i ∈ S, (a i - b i)^2) =
      (∑ i ∈ S, ((a i)^2 + (b i)^2)) - 2 * ∑ i ∈ S, a i * b i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  constructor <;> intro h' <;> linarith

theorem reflected_pair :
    min (34 % 72) (71 - 34 % 72 : ℕ) = min (37 % 72) (71 - 37 % 72) ∧
    ((86 : ℤ) - (-86))^2 = 29584 ∧ ((86 : ℤ) + (-86))^2 = 0 := by
  decide

theorem probe_blind (q : ℕ) (hq : q ∣ 1001) (K : ℕ → ℝ) :
    86 * K (Nat.gcd q 34) - 86 * K (Nat.gcd q 37) = 0 := by
  have ha : Nat.Coprime q 34 := Nat.Coprime.of_dvd_left hq (by decide : Nat.Coprime 1001 34)
  have hb : Nat.Coprime q 37 := Nat.Coprime.of_dvd_left hq (by decide : Nat.Coprime 1001 37)
  rw [ha.gcd_eq_one, hb.gcd_eq_one, sub_self]

theorem three_channels (a b c : ℝ) :
    (a + b + c)^2 / 3 + (a - b)^2 / 2 + (a + b - 2*c)^2 / 6 =
      a^2 + b^2 + c^2 := by
  ring

theorem odd_comb_floor (a b c x y : ℝ) :
    ((a - b)*y)^2 ≤ ((a+b)*x + c)^2 + ((a-b)*y)^2 := by
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem column_contrast {ι κ : Type} [Fintype ι] (J : Equiv.Perm ι) (T : Finset κ)
    (f : ι → κ → ℝ) (k : κ → ℝ) :
    (∑ i, ∑ j ∈ T, (f i j - f (J i) j) * k j) = 0 := by
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp J (fun i => ∑ j ∈ T, f i j * k j)).symm

theorem mixed_share (D : ℝ) :
    D - D / 72 - D / 1001 = (70999 / 72072 : ℝ) * D := by
  ring

end Comb10

#print axioms Comb10.column_contrast
#print axioms Comb10.mixed_share

#print axioms Comb10.drain_criterion
#print axioms Comb10.reflected_pair
#print axioms Comb10.probe_blind
#print axioms Comb10.three_channels
#print axioms Comb10.odd_comb_floor
