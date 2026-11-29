import ArcSharp
import RarityTransfer
import RosetteRH

noncomputable section
namespace RosetteSmallPrime
open Filter Finset ClockFourth Arc RosetteTail

/-- Fraction of a continuous turn occupied by the strict superlevel set. -/
def arcFraction (X : ℕ) (T : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, loud (circleEnergy (clockPolynomial X)) T x

theorem tick_arc_difference {X : ℕ} (hX : 1 ≤ X) (T : ℝ) :
    |tail (intensity X) T-arcFraction X T| ≤ 6*(X:ℝ)^(-(1/2:ℝ)) := by
  have hz : ∑ t : ZMod (period X), hit (intensity X) T t =
      ∑ j ∈ range (period X), hit (intensity X) T (j : ZMod (period X)) := by
    apply sum_bij' (fun (i : ZMod (period X)) _ => (i.val : ℕ))
      (fun (j : ℕ) _ => (j : ZMod (period X)))
    · intro i _ ; exact mem_range.mpr i.val_lt
    · simp
    · intro i _ ; simp
    · intro j hj ; exact ZMod.val_natCast_of_lt (mem_range.mp hj)
    · intro i _ ; simp
  unfold tail mean arcFraction
  rw [hz, ZMod.card]
  apply ((fair_clock_discrepancy_width X T).trans (fair_clock_width_decay X hX)).trans
  linarith [twice_bandwidth_power hX]

/-- The missing geometric estimate, with every quantifier fixed, is equivalent to RH. -/
theorem arc_rarity_iff_RH : PolynomialRarity arcFraction ↔ RiemannHypothesis := by
  have he : PolynomialRarity (fun X => tail (intensity X)) ↔ PolynomialRarity arcFraction := by
    apply rarity_transfer (L:=6) (b:=1/2) (by norm_num) (by norm_num)
    filter_upwards [eventually_ge_atTop 1] with X hX T
    exact tick_arc_difference hX T
  exact he.symm.trans tick_rarity_iff_RH

end RosetteSmallPrime
