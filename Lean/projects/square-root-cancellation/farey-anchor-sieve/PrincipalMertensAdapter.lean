import CompositeTransform
import CrystalBridge

/-! Identify the actual integer Farey coefficients with the modulus-one bridge. -/

namespace FareyComposite

open Finset Filter Asymptotics
open scoped Topology

theorem mertens_cast_eq_crystal (n : ℕ) :
    (mertens n : ℂ) = Ratioque.CrystalBridge.mertens (n : ℝ) := by
  unfold mertens Ratioque.CrystalBridge.mertens Ratioque.CrystalBridge.twistedMertens
  rw [Nat.floor_natCast, Int.cast_sum]
  apply sum_congr rfl
  intro k _
  have h : (1 : DirichletCharacter ℂ 1) k = 1 := by
    rw [Subsingleton.elim (k : ZMod 1) 1, map_one]
  simp [Ratioque.CrystalBridge.twistedCoeff, h]

theorem mertens_nat_bound_of_crystal
    (hM : Ratioque.CrystalBridge.MertensCancellation) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      ‖(mertens n : ℂ)‖ ≤ C * (n : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
  let t : ℝ := 1 / 2 + ε
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hreal : Ratioque.CrystalBridge.mertens =O[atTop] (fun x : ℝ => x ^ t) := hM ε hε
  have hnat := hreal.comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  obtain ⟨C, hC⟩ := isBigO_iff.mp hnat
  obtain ⟨K, hK⟩ := eventually_atTop.mp hC
  let B := ∑ n ∈ range K, ‖(mertens n : ℂ)‖
  have hB : 0 ≤ B := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨max C 0 + B, add_nonneg (le_max_right _ _) hB, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 1 ≤ (n : ℝ) ^ t := Real.one_le_rpow hn1 ht
  rcases le_or_gt K n with hkn | hnk
  · have hh := hK n hkn
    change ‖Ratioque.CrystalBridge.mertens (n : ℝ)‖ ≤ C * ‖(n : ℝ) ^ t‖ at hh
    rw [← mertens_cast_eq_crystal, Real.norm_of_nonneg (zero_le_one.trans hp)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left C 0])
      (zero_le_one.trans hp))
  · have hterm : ‖(mertens n : ℂ)‖ ≤ B :=
      single_le_sum (fun k _ => norm_nonneg (mertens k : ℂ)) (mem_range.mpr hnk)
    exact hterm.trans (calc
      B = B * 1 := by ring
      _ ≤ B * (n : ℝ) ^ t := mul_le_mul_of_nonneg_left hp hB
      _ ≤ (max C 0 + B) * (n : ℝ) ^ t :=
        mul_le_mul_of_nonneg_right (by linarith [le_max_right C 0]) (zero_le_one.trans hp))

end FareyComposite
