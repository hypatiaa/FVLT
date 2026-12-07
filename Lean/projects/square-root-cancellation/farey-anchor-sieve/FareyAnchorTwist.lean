import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-! Möbius inclusion–exclusion for character lifts, including shared primes in the levels. -/

open Finset
open scoped ArithmeticFunction.Moebius

namespace FareyAnchorSieve

private theorem sum_moebius_divisors (n : ℕ) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ)) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n)
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← Int.cast_sum, h]
  split <;> simp_all

/-- A lifted character is the original character times exclusion of primes in the
extra level. This holds even when the original and extra levels share primes. -/
theorem lift_eq_moebius_filter {f h : ℕ} [NeZero f] (hh : 0 < h)
    (χ : DirichletCharacter ℂ f) (k : ℕ) :
    χ.changeLevel (show f ∣ f*h from dvd_mul_right f h) (k : ZMod (f*h)) =
      χ (k : ZMod f) * ∑ d ∈ h.divisors.filter (· ∣ k), (ArithmeticFunction.moebius d : ℂ) := by
  have hg : (h.gcd k) ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left k hh)
  have hset : h.divisors.filter (· ∣ k) = (h.gcd k).divisors := by
    ext d
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hh.ne', hg, and_comm]
  rw [hset, sum_moebius_divisors]
  by_cases hf : k.Coprime f
  · by_cases hk : k.Coprime h
    · have hfh : k.Coprime (f*h) := Nat.coprime_mul_iff_right.mpr ⟨hf, hk⟩
      rw [if_pos (by simpa [Nat.Coprime, Nat.gcd_comm] using hk), mul_one]
      rw [← ZMod.coe_unitOfCoprime k hfh, DirichletCharacter.changeLevel_eq_cast_of_dvd,
        ZMod.coe_unitOfCoprime, ZMod.cast_natCast (dvd_mul_right f h)]
    · have hfh : ¬ k.Coprime (f*h) := fun h => hk (Nat.coprime_mul_iff_right.mp h).2
      rw [if_neg (by simpa [Nat.Coprime, Nat.gcd_comm] using hk), mul_zero]
      exact MulChar.map_nonunit _ (fun hu => hfh ((ZMod.isUnit_iff_coprime _ _).mp hu))
  · have hfh : ¬ k.Coprime (f*h) := fun h => hf (Nat.coprime_mul_iff_right.mp h).1
    rw [MulChar.map_nonunit χ (fun hu => hf ((ZMod.isUnit_iff_coprime _ _).mp hu)), zero_mul]
    exact MulChar.map_nonunit _ (fun hu => hfh ((ZMod.isUnit_iff_coprime _ _).mp hu))

private theorem sum_over_multiples {Z d : ℕ} (hd : 0 < d) (a : ℕ → ℂ) :
    (∑ k ∈ (Icc 1 Z).filter (d ∣ ·), a k) = ∑ j ∈ Icc 1 (Z/d), a (d*j) := by
  symm
  apply sum_bij (fun j _ => d*j)
  · intro j hj
    obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hj₁, ?_⟩, dvd_mul_right d j⟩
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hd).mp hj₂
  · intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_left hd hxy
  · intro k hk
    obtain ⟨hk, hdk⟩ := mem_filter.mp hk
    obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
    refine ⟨k/d, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hk₁ hdk) hd,
      Nat.div_le_div_right hk₂⟩, ?_⟩
    rw [mul_comm, Nat.div_mul_cancel hdk]
  · intros
    rfl

/-- Inclusion–exclusion for any finite coefficient sequence. -/
theorem sum_lifted_twist {f h : ℕ} [NeZero f] (hh : 0 < h)
    (χ : DirichletCharacter ℂ f) (Z : ℕ) (a : ℕ → ℂ) :
    (∑ k ∈ Icc 1 Z, a k * χ.changeLevel (show f ∣ f*h from dvd_mul_right f h)
        (k : ZMod (f*h))) =
      ∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℂ) * χ (d : ZMod f) *
        ∑ j ∈ Icc 1 (Z/d), a (d*j) * χ (j : ZMod f) := by
  simp_rw [lift_eq_moebius_filter hh, ← mul_assoc, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [← sum_filter, sum_over_multiples (Nat.pos_of_mem_divisors hd)]
  apply sum_congr rfl
  intro j _
  rw [Nat.cast_mul, map_mul]
  ring

/-- The expansion specialized to the quotient-indexed Mertens coefficients. -/
theorem sum_lifted_mertens_twist {f h : ℕ} [NeZero f] (hh : 0 < h)
    (χ : DirichletCharacter ℂ f) (Z : ℕ) (M : ℕ → ℤ) :
    (∑ k ∈ Icc 1 Z, (M (Z/k) : ℂ) * χ.changeLevel (show f ∣ f*h from dvd_mul_right f h)
        (k : ZMod (f*h))) =
      ∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℂ) * χ (d : ZMod f) *
        ∑ j ∈ Icc 1 (Z/d), (M ((Z/d)/j) : ℂ) * χ (j : ZMod f) := by
  rw [sum_lifted_twist hh]
  simp_rw [Nat.div_div_eq_div_mul]

/-- The Cauchy–Schwarz loss from expanding an imprimitive twist is the number of
divisors of the extra level. The complex Möbius-character factors have norm at most one. -/
theorem sum_lifted_mertens_twist_norm_sq_le {f h : ℕ} [NeZero f] (hh : 0 < h)
    (χ : DirichletCharacter ℂ f) (Z : ℕ) (M : ℕ → ℤ) :
    ‖∑ k ∈ Icc 1 Z, (M (Z/k) : ℂ) * χ.changeLevel (show f ∣ f*h from dvd_mul_right f h)
        (k : ZMod (f*h))‖^2 ≤
      (h.divisors.card : ℝ) * ∑ d ∈ h.divisors,
        ‖∑ j ∈ Icc 1 (Z/d), (M ((Z/d)/j) : ℂ) * χ (j : ZMod f)‖^2 := by
  rw [sum_lifted_mertens_twist hh]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans
    ((sq_sum_le_card_mul_sum_sq ..).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro d _
  have hμ : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  have hχ := χ.norm_le_one (d : ZMod f)
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [norm_mul, norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact mul_le_one₀ hμ (norm_nonneg _) hχ

end FareyAnchorSieve
