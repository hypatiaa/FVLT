import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Finite Abel summation and the square sum of the principal Mertens coefficients. -/

open Finset

namespace FareyAnchorSieve

private theorem sum_Icc_one_succ {R : Type*} [AddCommMonoid R] (a : ℕ → R) (n : ℕ) :
    (∑ i ∈ Icc 1 (n + 1), a i) = (∑ i ∈ Icc 1 n, a i) + a (n + 1) := by
  have hi : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  rw [hi, sum_insert (by simp), add_comm]

/-- A quadratic bound on cumulative conductor energy gives a linear bound on the
inverse-conductor weighted energy. The constant part telescopes exactly. -/
theorem weightedPrefix_le {A E : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    {energy : ℕ → ℝ}
    (hprefix : ∀ Q : ℕ, (∑ f ∈ Icc 1 Q, energy f) ≤ ((Q : ℝ)^2 + A) * E)
    (Q : ℕ) : (∑ f ∈ Icc 1 Q, energy f / (f : ℝ)) ≤ (2 * (Q : ℝ) + A) * E := by
  let P (n : ℕ) := ∑ f ∈ Icc 1 n, energy f
  let W (n : ℕ) := ∑ f ∈ Icc 1 n, energy f / (f : ℝ)
  have hP (n : ℕ) : P (n + 1) = P n + energy (n + 1) := sum_Icc_one_succ energy n
  have hW (n : ℕ) : W (n + 1) = W n + energy (n + 1) / ((n + 1 : ℕ) : ℝ) :=
    sum_Icc_one_succ _ n
  have hab (n : ℕ) : 0 < n → W n ≤ P n / (n : ℝ) +
      ((n : ℝ) - 1 + A * (1 - 1 / (n : ℝ))) * E := by
    induction n with
    | zero => omega
    | succ n ih =>
      intro _
      by_cases hn : n = 0
      · subst n
        simp [P, W]
      have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have hx : 0 < (n : ℝ) := by exact_mod_cast hnpos
      have hx' : 0 < (n : ℝ) + 1 := by positivity
      let w : ℝ := 1 / (n : ℝ) - 1 / ((n : ℝ) + 1)
      have hw_eq : w = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
        dsimp [w]
        field_simp
        ring
      have hw : 0 ≤ w := by rw [hw_eq]; positivity
      have hw_quad : (n : ℝ)^2 * w ≤ 1 := by
        rw [hw_eq]
        have heq : (n : ℝ)^2 * (1 / ((n : ℝ) * ((n : ℝ) + 1))) =
            (n : ℝ) / ((n : ℝ) + 1) := by
          field_simp
        rw [heq, div_le_one hx']
        linarith
      have hterm : P n * w ≤ (1 + A * w) * E := calc
        P n * w ≤ (((n : ℝ)^2 + A) * E) * w :=
          mul_le_mul_of_nonneg_right (hprefix n) hw
        _ = ((n : ℝ)^2 * w + A * w) * E := by ring
        _ ≤ (1 + A * w) * E :=
          mul_le_mul_of_nonneg_right (add_le_add hw_quad le_rfl) hE
      rw [hW n, hP n, Nat.cast_succ]
      calc
        W n + energy (n + 1) / ((n : ℝ) + 1) ≤
            (P n / (n : ℝ) + ((n : ℝ) - 1 + A * (1 - 1 / (n : ℝ))) * E) +
            energy (n + 1) / ((n : ℝ) + 1) := add_le_add (ih hnpos) le_rfl
        _ = (P n + energy (n + 1)) / ((n : ℝ) + 1) +
            ((n : ℝ) - 1 + A * (1 - 1 / (n : ℝ))) * E + P n * w := by
              dsimp [w]; ring
        _ ≤ (P n + energy (n + 1)) / ((n : ℝ) + 1) +
            ((n : ℝ) - 1 + A * (1 - 1 / (n : ℝ))) * E + (1 + A * w) * E :=
              add_le_add le_rfl hterm
        _ = (P n + energy (n + 1)) / ((n : ℝ) + 1) +
            ((n : ℝ) + 1 - 1 + A * (1 - 1 / ((n : ℝ) + 1))) * E := by
              dsimp [w]; ring
  by_cases hQ : Q = 0
  · subst Q
    simp [mul_nonneg hA hE]
  have hQpos : 0 < Q := Nat.pos_of_ne_zero hQ
  have hx : 0 < (Q : ℝ) := by exact_mod_cast hQpos
  have hlast : P Q / (Q : ℝ) ≤ (((Q : ℝ)^2 + A) * E) / (Q : ℝ) :=
    div_le_div_of_nonneg_right (hprefix Q) hx.le
  change W Q ≤ _
  calc
    W Q ≤ P Q / (Q : ℝ) + ((Q : ℝ) - 1 + A * (1 - 1 / (Q : ℝ))) * E := hab Q hQpos
    _ ≤ (((Q : ℝ)^2 + A) * E) / (Q : ℝ) +
        ((Q : ℝ) - 1 + A * (1 - 1 / (Q : ℝ))) * E := add_le_add hlast le_rfl
    _ = (2 * (Q : ℝ) - 1 + A) * E := by
      field_simp
      ring
    _ ≤ (2 * (Q : ℝ) + A) * E := mul_le_mul_of_nonneg_right (by linarith) hE

/-- The initial coefficient energy to which the primitive character sieve is applied. -/
noncomputable def coeffEnergy (M : ℕ → ℤ) (Z : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 Z, ‖(M (Z/m) : ℂ)‖^2

theorem coeffEnergy_nonneg (M : ℕ → ℤ) (Z : ℕ) : 0 ≤ coeffEnergy M Z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The principal pointwise estimate at exponent `1/2 + δ/2` gives a uniform
square-sum estimate at exponent `1 + δ`. -/
theorem coeffEnergy_le {M : ℕ → ℤ} {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hM : ∀ n : ℕ, 0 < n → ‖(M n : ℂ)‖ ≤ C * (n : ℝ)^((1 + δ) / 2)) (Z : ℕ) :
    coeffEnergy M Z ≤
      (C^2 * (∑' m : ℕ, 1 / (m : ℝ)^(1 + δ))) * (Z : ℝ)^(1 + δ) := by
  have hs := Real.summable_one_div_nat_rpow.mpr (show 1 < 1 + δ by linarith)
  have hsum := hs.sum_le_tsum (Icc 1 Z) (fun m _ => by positivity)
  have hbase : 0 ≤ C^2 * (Z : ℝ)^(1 + δ) := by positivity
  calc
    coeffEnergy M Z ≤ ∑ m ∈ Icc 1 Z,
        (C^2 * (Z : ℝ)^(1 + δ)) * (1 / (m : ℝ)^(1 + δ)) := by
      apply sum_le_sum
      intro m hm
      obtain ⟨hmpos, hmZ⟩ := mem_Icc.mp hm
      have hq : 0 < Z / m := Nat.div_pos hmZ hmpos
      have hmreal : 0 < (m : ℝ) := by exact_mod_cast hmpos
      have hZdiv : ((Z/m : ℕ) : ℝ) ≤ (Z : ℝ) / (m : ℝ) := by
        apply (le_div_iff₀ hmreal).mpr
        exact_mod_cast Nat.div_mul_le_self Z m
      have hmon := Real.rpow_le_rpow (Nat.cast_nonneg (Z/m)) hZdiv
        (show 0 ≤ (1 + δ) / 2 by positivity)
      have h := pow_le_pow_left₀ (norm_nonneg (M (Z/m) : ℂ))
        ((hM (Z/m) hq).trans (mul_le_mul_of_nonneg_left hmon hC)) 2
      refine h.trans_eq ?_
      have hsquare : (((Z : ℝ) / (m : ℝ))^((1 + δ) / 2))^2 =
          ((Z : ℝ) / (m : ℝ))^(1 + δ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity :
          0 ≤ (Z : ℝ) / (m : ℝ))]
        norm_num only [Nat.cast_ofNat]
        rw [show (1 + δ) / 2 * 2 = 1 + δ by ring]
      rw [mul_pow, hsquare, Real.div_rpow (Nat.cast_nonneg Z) hmreal.le]
      ring
    _ = (C^2 * (Z : ℝ)^(1 + δ)) * ∑ m ∈ Icc 1 Z, 1 / (m : ℝ)^(1 + δ) := by
      rw [mul_sum]
    _ ≤ (C^2 * (Z : ℝ)^(1 + δ)) * (∑' m : ℕ, 1 / (m : ℝ)^(1 + δ)) :=
      mul_le_mul_of_nonneg_left hsum hbase
    _ = (C^2 * (∑' m : ℕ, 1 / (m : ℝ)^(1 + δ))) * (Z : ℝ)^(1 + δ) := by ring

end FareyAnchorSieve
