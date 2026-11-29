import Verified
import CoreTail

noncomputable section
namespace RosetteSmallPrime
open Finset Filter RosetteTail ClockFourth
open RHConnections.ArithmeticFourierInversion RHConnections.MertensCriterion

theorem coefficient_eq_M (X d : ℕ) : mertensCoefficient X d = M (X/d) := by
  have heq : Icc 1 (X/d) = Ioc 0 (X/d) := by ext j ; simp ; omega
  rw [mertensCoefficient, heq, M]
  rfl

theorem one_mode_le {X : ℕ} (hX : 1 ≤ X) : M X ^ 2 ≤ coreEnergy X := by
  have h1 : 1 ∈ support X := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,hX⟩,by simp⟩
  have h := single_le_sum (f:=fun d => (mertensCoefficient X d)^2) (fun _ _ => sq_nonneg _) h1
  rw [coefficient_eq_M X 1, Nat.div_one] at h
  exact h

theorem mertens_of_one_mode {E : ℕ → ℝ} (hMode : ∀ n, 1 ≤ n → M n ^ 2 ≤ E n)
    (h : EnergyGrowth E) (ε : ℝ) (hε : 0<ε) :
    NaturalPowerBound M (1/2+ε) := by
  obtain ⟨K,hK,hb⟩ := h (2*ε) (by positivity)
  obtain ⟨L,hL⟩ := eventually_atTop.mp hb
  let B := ∑ n ∈ range L, |M n|
  have hp : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨max (Real.sqrt K) B, le_max_of_le_left (Real.sqrt_nonneg _) , ?_⟩
  intro n hn
  have nx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have nx0 : (0:ℝ) < n := by linarith
  by_cases hnl : L ≤ n
  · have hl := (hMode n hn).trans (hL n hnl)
    have he : ((n:ℝ)^(1/2+ε))^2 = (n:ℝ)^(1+2*ε) := by
      rw [← Real.rpow_mul_natCast nx0.le]
      congr 1
      push_cast
      ring
    have hv : |M n| ≤ Real.sqrt K*(n:ℝ)^(1/2+ε) := by
      have hs := Real.sq_sqrt hK.le
      have sqb : (Real.sqrt K*(n:ℝ)^(1/2+ε))^2 = K*(n:ℝ)^(1+2*ε) := by
        rw [mul_pow,hs,he]
      rw [← sq_abs, ←sqb] at hl
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hl
    exact hv.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  · exact (single_le_sum (f:=fun n => |M n|) (fun n _ => abs_nonneg _) (mem_range.mpr (by omega : n<L))).trans
      (le_mul_of_one_le_right hp (Real.one_le_rpow nx (by linarith : 0 ≤ 1/2+ε)) |>.trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))

theorem core_growth_to_mertens (h : EnergyGrowth coreEnergy) (ε : ℝ) (hε : 0<ε) :
    NaturalPowerBound M (1/2+ε) :=
  mertens_of_one_mode (fun _ hn => one_mode_le hn) h ε hε

theorem core_growth_of_mertens
    (h : ∀ ε : ℝ, 0<ε → NaturalPowerBound M (1/2+ε)) : EnergyGrowth coreEnergy := by
  intro ε hε
  obtain ⟨K,hK,hM⟩ := h (ε/2) (by positivity)
  let p (d:ℕ) := 1/(d:ℝ)^(1+ε)
  have hs : Summable p := Real.summable_one_div_nat_rpow.mpr (by linarith)
  have hpos : ∀d, 0 ≤ p d := by intro d; dsimp [p]; positivity
  let A := K^2 * ∑' j, p j
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg _) (tsum_nonneg hpos)
  refine ⟨A+1,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop 1] with X hX
  have per (d : ℕ) (hd : d ∈ support X) :
      (mertensCoefficient X d)^2 ≤ (K^2*(X:ℝ)^(1+ε))*p d := by
    have hd' := mem_Icc.mp (mem_filter.mp hd).1
    have dp : (0:ℝ)<d := by exact_mod_cast hd'.1
    have hb := (hM (X/d) (Nat.div_pos hd'.2 hd'.1)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_div_le : ((X/d:ℕ):ℝ) ≤ (X:ℝ)/d)
        (by linarith : 0 ≤ 1/2+ε/2)) hK)
    rw [coefficient_eq_M, ←sq_abs]
    calc
      _ ≤ (K*((X:ℝ)/d)^(1/2+ε/2))^2 := by gcongr
      _ = _ := by
        rw [mul_pow, ←Real.rpow_mul_natCast (div_nonneg (Nat.cast_nonneg _) dp.le)]
        norm_cast
        rw [show (1/2+ε/2)*(2:ℝ) = 1+ε by ring, Real.div_rpow (Nat.cast_nonneg _) dp.le]
        dsimp [p]; ring
  calc
    _ ≤ ∑ d ∈ support X, (K^2*(X:ℝ)^(1+ε))*p d := sum_le_sum per
    _ ≤ (K^2*(X:ℝ)^(1+ε))*∑' j, p j := by
      rw [← mul_sum]; gcongr ; exact hs.sum_le_tsum _ (fun i _ => hpos i)
    _ = A*(X:ℝ)^(1+ε) := by dsimp only [A]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The attachment uses the arithmetic-Fourier project's preexisting Mertens criterion. -/
theorem core_growth_iff_RH : EnergyGrowth coreEnergy ↔ RiemannHypothesis :=
  ⟨fun h => riemannHypothesis_of_mertens
    (mertensCancellation_of_natural_power_bounds (core_growth_to_mertens h)),
   fun h => core_growth_of_mertens (natural_mertens_bounds_of_RH h)⟩

theorem tick_rarity_iff_RH :
    PolynomialRarity (fun X => tail (intensity X)) ↔ RiemannHypothesis :=
  core_growth_iff_tick_rarity.symm.trans core_growth_iff_RH

end RosetteSmallPrime
