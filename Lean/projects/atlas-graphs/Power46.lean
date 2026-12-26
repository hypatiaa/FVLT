import Dilation19Over13
import Dilation46
open Dilation19Over13 Dilation46
namespace Power46

theorem prefix_eq (y : ℝ) : Areal y = F ⌊y⌋₊ := by
  unfold Areal F f
  rw [Finset.sum_filter]
  rfl

theorem total_eq (x : ℝ) : Treal x = T ⌊x⌋₊ := by
  unfold Treal Wreal T
  rw [left,right]
  simp only [prefix_eq, div_div]
  norm_num
  have d (m : ℕ) : ⌊x / (m:ℝ)⌋₊ = ⌊x⌋₊ / m := Nat.floor_div_natCast x m
  have h1 := d 209
  have h2 := d 266
  have h3 := d 143
  have h4 := d 182
  norm_num at h1 h2 h3 h4
  rw [h1,h2,h3,h4]

def Bound (θ : ℝ) (g : ℕ → ℝ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |g n| ≤ C * (n : ℝ)^θ

theorem power_iff {θ : ℝ} (hθ : 0 < θ) : Bound θ T ↔ Bound θ F := by
  constructor
  · rintro ⟨C,hc,h⟩
    have hh : ∀ x : ℝ, 0 ≤ x → |Treal x| ≤ C * x^θ := by
      intro x hx
      rw [total_eq]
      exact (h _).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (Nat.floor_le hx) hθ.le) hc)
    have g := Areal_bound_of_Treal_bound hc hθ hh
    have ha : 0 < 1 - (13 / 19 : ℝ)^θ := sub_pos.mpr
      (Real.rpow_lt_one (by norm_num) (by norm_num) hθ)
    have hb : 0 < 1 - (11 / 14 : ℝ)^θ := sub_pos.mpr
      (Real.rpow_lt_one (by norm_num) (by norm_num) hθ)
    refine ⟨C * (13:ℝ)^θ / (1-(13/19:ℝ)^θ) * (11:ℝ)^θ / (1-(11/14:ℝ)^θ), by positivity, ?_⟩
    intro n
    simpa only [prefix_eq, Nat.floor_natCast] using g n (by positivity)
  · rintro ⟨C,hc,h⟩
    refine ⟨4*C, by positivity, ?_⟩
    intro n
    have b (m : ℕ) (hm : m ≤ n) : |F m| ≤ C*(n:ℝ)^θ :=
      (h m).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) hθ.le) hc)
    unfold T
    rw [left,right]
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_sub _ _) (abs_sub _ _)).trans
    linarith [b (n/209) (by omega), b (n/266) (by omega),
      b (n/143) (by omega), b (n/182) (by omega)]
#print axioms total_eq
#print axioms power_iff
end Power46
