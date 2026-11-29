import ClockFourth
import TailBounds
import DivisorLoss

noncomputable section
open Finset Filter RosetteTail
open RosetteSmallPrime.ClockFourth

namespace RosetteSmallPrime

/-- Squared amplitude of the actual small-prime Möbius polynomial at a fair tick. -/
def intensity (X : ℕ) (t : ZMod (period X)) : ℝ :=
  ‖clock (support X) (frequency X) (mertensCoefficient X) t‖^2

def coreEnergy (X : ℕ) : ℝ := ∑ d ∈ support X, (mertensCoefficient X d)^2

theorem fair_mean_eq {X : ℕ} (hX : 8 ≤ X) : mean (intensity X) = coreEnergy X := by
  have hn : (period X : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (period X)
  simp only [mean, intensity, ZMod.card, small_prime_second hX, mul_div_cancel_left₀ _ hn,
    coreEnergy]

theorem product_divisor_loss {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ products (support X), (n.divisors.card : ℝ) ≤ (X:ℝ)^a := by
  obtain ⟨K, _, h⟩ := divisor_power_bound (a := a/4) (by linarith)
  have grows : Tendsto (fun X : ℕ => (X:ℝ)^(a/2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < a/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [grows.eventually_ge_atTop K, eventually_ge_atTop 1] with X hK hX n hn
  obtain ⟨⟨i,j⟩, hij, rfl⟩ := mem_image.mp hn
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  have hi' := mem_Icc.mp (mem_filter.mp hi).1
  have hj' := mem_Icc.mp (mem_filter.mp hj).1
  have hnpos : 0 < i*j := Nat.mul_pos hi'.1 hj'.1
  have hle : ((i*j:ℕ):ℝ) ≤ (X:ℝ)^2 := by
    exact_mod_cast (show i*j ≤ X^2 by simpa only [sq] using Nat.mul_le_mul hi'.2 hj'.2)
  have x : 0 < (X:ℝ) := by exact_mod_cast hX
  have hx : ((i*j:ℕ):ℝ)^(a/4) ≤ (X:ℝ)^(a/2) := by
    calc
      _ ≤ ((X:ℝ)^2)^(a/4) := Real.rpow_le_rpow (by positivity) hle (by linarith)
      _ = (X:ℝ)^(a/2) := by
        rw [← Real.rpow_natCast (X:ℝ) 2, ← Real.rpow_mul x.le]
        norm_num
        congr 1
        ring
  calc
    _ ≤ K*((i*j:ℕ):ℝ)^(a/4) := h _ hnpos.ne'
    _ ≤ (X:ℝ)^(a/2)*(X:ℝ)^(a/2) := by
      exact mul_le_mul hK hx (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add x, show a/2+a/2=a by ring]

/-- The fourth moment can exceed the squared second moment only by a subpower factor. -/
theorem fair_subpower {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℕ in atTop, mean (fun t => (intensity X t)^2) ≤ (X:ℝ)^a*(mean (intensity X))^2 := by
  filter_upwards [product_divisor_loss ha, eventually_ge_atTop 8] with X hK hX
  rw [fair_mean_eq hX]
  simpa only [RosetteTail.mean, intensity, ZMod.card, ← pow_mul, coreEnergy] using
    (fair_fourth_le hX (mertensCoefficient X) ((X:ℝ)^a) hK)

/-- Polynomial rarity at every superlinear level is equivalent to core-energy growth. -/
theorem core_growth_iff_tick_rarity :
    EnergyGrowth coreEnergy ↔ PolynomialRarity (fun X => tail (intensity X)) := by
  have equ : EnergyGrowth coreEnergy ↔ EnergyGrowth (fun X => mean (intensity X)) := by
    unfold EnergyGrowth
    apply forall_congr' ; intro ε
    apply forall_congr' ; intro _
    apply exists_congr ; intro K
    apply and_congr_right ; intro _
    apply Filter.eventually_congr
    filter_upwards [eventually_ge_atTop 8] with X hX
    rw [fair_mean_eq hX]
  exact equ.trans (growth_iff_rarity intensity (fun _ _ => sq_nonneg _)
    (fun _ ha => fair_subpower ha))

end RosetteSmallPrime
