import Mathlib

/-! Exact decomposition of the centered integer counting kernel by quotient.
The weights can be the signed Möbius pair counts at each product. -/

open Finset

namespace SignedProductQuotients

noncomputable section

/-- The integer counting kernel with its linear main term subtracted. -/
def centeredFloor (X m : ℕ) : ℝ :=
  ((X / m : ℕ) : ℝ) - ((X / (3 * m) : ℕ) : ℝ) -
    2 * (X : ℝ) / (3 * (m : ℝ))

theorem third_quotient (X m : ℕ) : X / (3 * m) = (X / m) / 3 := by
  rw [Nat.div_div_eq_div_mul, mul_comm m 3]

theorem centeredFloor_eq_quotient (X m : ℕ) :
    centeredFloor X m =
      ((X / m : ℕ) : ℝ) - (((X / m) / 3 : ℕ) : ℝ) - (2 * (X : ℝ) / 3) / m := by
  rw [centeredFloor, third_quotient, div_div]

/-- The quotient residue controls the constant in each centered bin. -/
theorem centeredFloor_eq_remainder {X m : ℕ} (hm : 0 < m) :
    centeredFloor X m =
      (((X / m) % 3 : ℕ) : ℝ) / 3 - (2 / 3 : ℝ) * (((X % m : ℕ) : ℝ) / m) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  have hq : (((X / m) % 3 : ℕ) : ℝ) + 3 * (((X / m) / 3 : ℕ) : ℝ) =
      ((X / m : ℕ) : ℝ) := by
    exact_mod_cast Nat.mod_add_div (X / m) 3
  have hX : ((X % m : ℕ) : ℝ) + (m : ℝ) * ((X / m : ℕ) : ℝ) = (X : ℝ) := by
    exact_mod_cast Nat.mod_add_div X m
  have hratio : (X : ℝ) / m = ((X % m : ℕ) : ℝ) / m + ((X / m : ℕ) : ℝ) := by
    rw [← hX, add_div, mul_comm (m : ℝ), mul_div_cancel_right₀ _ hmR]
  rw [centeredFloor_eq_quotient, show (2 * (X : ℝ) / 3) / m =
    (2 / 3 : ℝ) * ((X : ℝ) / m) by ring, hratio]
  linarith only [hq]

theorem centeredFloor_bounds {X m : ℕ} (hm : 0 < m) :
    -(2 / 3 : ℝ) < centeredFloor X m ∧ centeredFloor X m ≤ 2 / 3 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hr : (((X % m : ℕ) : ℝ) / m) < 1 := by
    apply (div_lt_one hmR).2
    exact_mod_cast Nat.mod_lt X hm
  have hr0 : 0 ≤ (((X % m : ℕ) : ℝ) / m) := by positivity
  have hq : ((((X / m) % 3 : ℕ) : ℝ)) ≤ 2 := by
    exact_mod_cast (show (X / m) % 3 ≤ 2 by omega)
  have hq0 : 0 ≤ ((((X / m) % 3 : ℕ) : ℝ)) := by positivity
  rw [centeredFloor_eq_remainder hm]
  constructor <;> linarith

theorem centeredFloor_nonpos_of_residue_zero {X m : ℕ} (hm : 0 < m)
    (h : (X / m) % 3 = 0) : centeredFloor X m ≤ 0 := by
  rw [centeredFloor_eq_remainder hm, h]
  have hr : 0 ≤ (((X % m : ℕ) : ℝ) / m) := by positivity
  simp only [Nat.cast_zero, zero_div, zero_sub]
  linarith only [hr]

theorem centeredFloor_pos_of_residue_two {X m : ℕ} (hm : 0 < m)
    (h : (X / m) % 3 = 2) : 0 < centeredFloor X m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hr : (((X % m : ℕ) : ℝ) / m) < 1 := by
    apply (div_lt_one hmR).2
    exact_mod_cast Nat.mod_lt X hm
  rw [centeredFloor_eq_remainder hm, h]
  norm_num
  linarith only [hr]

/-- Large quotients restrict the product to a short initial range. -/
theorem quotient_threshold_iff {X m Q : ℕ} (hm : 0 < m) (hQ : 0 < Q) :
    Q ≤ X / m ↔ m ≤ X / Q := by
  rw [Nat.le_div_iff_mul_le hm, Nat.le_div_iff_mul_le hQ, mul_comm Q m]

/-- Triangle bound in terms of the supported product mass. -/
theorem centered_sum_abs_le (X : ℕ) (products : Finset ℕ) (w : ℕ → ℝ)
    (hpos : ∀ m ∈ products, 0 < m) :
    |∑ m ∈ products, w m * centeredFloor X m| ≤
      (2 / 3 : ℝ) * ∑ m ∈ products, |w m| := by
  calc
    _ ≤ ∑ m ∈ products, |w m * centeredFloor X m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ products, (2 / 3 : ℝ) * |w m| := by
      refine Finset.sum_le_sum ?_
      intro m hm
      have hb := centeredFloor_bounds (X := X) (hpos m hm)
      have ha : |centeredFloor X m| ≤ (2 / 3 : ℝ) := abs_le.mpr ⟨hb.1.le, hb.2⟩
      rw [abs_mul, mul_comm (2 / 3 : ℝ)]
      exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Group the centered sum into a signed mass and reciprocal moment in
each quotient bin, with all original coefficients left signed. -/
theorem centered_sum_by_quotient (X : ℕ) (products : Finset ℕ) (w : ℕ → ℝ) :
    (∑ m ∈ products, w m * centeredFloor X m) =
      ∑ q ∈ products.image (fun m => X / m),
        (((q : ℝ) - ((q / 3 : ℕ) : ℝ)) *
            (∑ m ∈ products.filter (fun m => X / m = q), w m) -
          (2 * (X : ℝ) / 3) * (∑ m ∈ products.filter (fun m => X / m = q), w m / m)) := by
  classical
  have hbin (q : ℕ) :
      (∑ m ∈ products.filter (fun m => X / m = q), w m * centeredFloor X m) =
        (((q : ℝ) - ((q / 3 : ℕ) : ℝ)) *
            ∑ m ∈ products.filter (fun m => X / m = q), w m) -
          (2 * (X : ℝ) / 3) * ∑ m ∈ products.filter (fun m => X / m = q), w m / m := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [centeredFloor_eq_quotient, (Finset.mem_filter.mp hm).2]
    ring
  have hmaps : ∀ m ∈ products, X / m ∈ products.image (fun a => X / a) :=
    fun m hm => Finset.mem_image_of_mem (fun a => X / a) hm
  simpa only [hbin] using
    (Finset.sum_fiberwise_of_maps_to hmaps (fun m => w m * centeredFloor X m)).symm

end

end SignedProductQuotients

#print axioms SignedProductQuotients.third_quotient
#print axioms SignedProductQuotients.centeredFloor_eq_remainder
#print axioms SignedProductQuotients.centeredFloor_bounds
#print axioms SignedProductQuotients.centeredFloor_nonpos_of_residue_zero
#print axioms SignedProductQuotients.centeredFloor_pos_of_residue_two
#print axioms SignedProductQuotients.quotient_threshold_iff
#print axioms SignedProductQuotients.centered_sum_abs_le
#print axioms SignedProductQuotients.centered_sum_by_quotient
