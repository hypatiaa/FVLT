import CoreTail

noncomputable section
open Finset Filter RosetteTail RosetteSmallPrime.ClockFourth

namespace RosetteSmallPrime

def highWeight (X m d : ℕ) : ℝ := if m < d then mertensCoefficient X d else 0

private theorem coeff_le {X d : ℕ} (hd : 0 < d) :
    |mertensCoefficient X d| ≤ (X:ℝ)/d := by
  calc
    _ ≤ ∑ j ∈ Icc 1 (X/d), |((ArithmeticFunction.moebius j : ℤ):ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Icc 1 (X/d), (1:ℝ) := by
      apply sum_le_sum ; intro j _
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := j)
    _ = ((X/d:ℕ):ℝ) := by simp
    _ ≤ _ := by
      apply (le_div_iff₀ (by exact_mod_cast hd)).2
      exact_mod_cast Nat.div_mul_le_self X d

private def diff (X d : ℕ) := 2*(X:ℝ)^2*(1/(d:ℝ)-1/((d:ℝ)+1))

private theorem diff_nonneg {X d : ℕ} (hd : 0 < d) : 0 ≤ diff X d := by
  have dpos : 0 < (d:ℝ) := by exact_mod_cast hd
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (one_div_le_one_div_of_le dpos (by linarith)))

private theorem telescope {m X : ℕ} (hm : m ≤ X) :
    ∑ d ∈ Ioc m X, diff X d = 2*(X:ℝ)^2*(1/((m:ℝ)+1)-1/((X:ℝ)+1)) := by
  suffices ∀ k : ℕ, m ≤ k → ∑ d ∈ Ioc m k, diff X d =
      2*(X:ℝ)^2*(1/((m:ℝ)+1)-1/((k:ℝ)+1)) from this _ hm
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ioc_succ_top hk, ih]
    simp only [diff, Nat.cast_succ]
    ring

/-- At all cutoffs the large indices cost at most twice X²/(m+1). -/
theorem high_energy_le {X m : ℕ} (hm : m ≤ X) :
    ∑ d ∈ support X, highWeight X m d ^ 2 ≤ 2*(X:ℝ)^2/((m:ℝ)+1) := by
  have hsum : ∑ d ∈ support X, highWeight X m d ^ 2 =
      ∑ d ∈ (support X).filter (m < ·), (mertensCoefficient X d)^2 := by
    rw [sum_filter]
    apply sum_congr rfl ; intro d _
    by_cases h : m < d <;> simp [highWeight,h]
  rw [hsum]
  calc
    _ ≤ ∑ d ∈ (support X).filter (m < ·), diff X d := by
      apply sum_le_sum ; intro d hd
      have dpos : 0 < d := lt_of_le_of_lt (Nat.zero_le m) (mem_filter.mp hd).2
      have dp : 0 < (d:ℝ) := by exact_mod_cast dpos
      have hd1 : (1:ℝ) ≤ d := by exact_mod_cast dpos
      have h := coeff_le (X:=X) dpos
      calc
        _ ≤ ((X:ℝ)/d)^2 := by rw [← sq_abs]; gcongr
        _ ≤ _ := by
          unfold diff
          field_simp
          nlinarith [mul_nonneg (sq_nonneg (X:ℝ)) (sub_nonneg.mpr hd1)]
    _ ≤ ∑ d ∈ Ioc m X, diff X d := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        exact mem_Ioc.mpr ⟨(mem_filter.mp hd).2,
          (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).2⟩
      · intro d hd _
        exact diff_nonneg (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hd).1)
    _ ≤ _ := by
      rw [telescope hm]
      simpa only [div_eq_mul_inv, one_mul] using
        (mul_le_mul_of_nonneg_left (sub_le_self (1/((m:ℝ)+1))
          (by positivity : 0 ≤ 1/((X:ℝ)+1))) (by positivity : 0 ≤ 2*(X:ℝ)^2))

def highIntensity (X m : ℕ) (t : ZMod (period X)) : ℝ :=
  ‖clock (support X) (frequency X) (highWeight X m) t‖^2

theorem high_tail_le {X m : ℕ} (hX : 8 ≤ X) (hm : m ≤ X) {T K : ℝ} (hT : 0 < T)
    (hK : ∀ n ∈ products (support X), (n.divisors.card : ℝ) ≤ K) (hK0 : 0 ≤ K) :
    tail (highIntensity X m) T ≤ K*(2*(X:ℝ)^2/((m:ℝ)+1))^2 / T^2 := by
  have eq : tail (highIntensity X m) T =
      tail (fun t => highIntensity X m t ^ 2) (T^2) := by
    unfold tail hit
    congr 1 ; funext t
    have ht : 0 ≤ highIntensity X m t := sq_nonneg _
    by_cases hh : T < highIntensity X m t
    · simp [hh, (sq_lt_sq' (by linarith) hh)]
    · have H : highIntensity X m t ^ 2 ≤ T^2 := by nlinarith [sq_nonneg (T - highIntensity X m t),mul_nonneg ht (sub_nonneg.mpr (le_of_not_gt hh))]
      simp [hh,not_lt.mpr H]
  rw [eq]
  apply (markov (fun _ => sq_nonneg _) (sq_pos_of_pos hT)).trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have four := fair_fourth_le hX (highWeight X m) K hK
  simp only [mean, highIntensity, ZMod.card, ←pow_mul]
  apply four.trans
  exact mul_le_mul_of_nonneg_left (by
    have he := high_energy_le hm
    have hpos : 0 ≤ ∑ d ∈ support X, highWeight X m d ^ 2 := by positivity
    nlinarith [mul_nonneg hpos (sub_nonneg.mpr he),sq_nonneg (2*(X:ℝ)^2/((m:ℝ)+1) - ∑ d ∈ support X, highWeight X m d ^ 2)]) hK0

/-- The high-index clock by itself has a power-saving loud fraction at every superlinear
    level in the indicated range. The loss a may be arbitrarily small. -/
theorem high_tail_subpower {ε a : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (ha : 0 < a) :
    ∀ᶠ X : ℕ in atTop,
      tail (highIntensity X ⌊(X:ℝ)^(1-ε/2)⌋₊) ((X:ℝ)^(1+ε)) ≤ 4*(X:ℝ)^(a-ε) := by
  filter_upwards [eventually_ge_atTop 8, product_divisor_loss ha] with X hX hτ
  have x1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have xp : (0:ℝ) < X := by linarith
  let m := ⌊(X:ℝ)^(1-ε/2)⌋₊
  have mr : (m:ℝ) ≤ (X:ℝ)^(1-ε/2) := Nat.floor_le (by positivity)
  have ml : m ≤ X := by
    have step : (X:ℝ)^(1-ε/2) ≤ (X:ℝ)^((1:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
    exact_mod_cast (mr.trans (by simpa using step) : (m:ℝ) ≤ X)
  have mhi : (X:ℝ)^(1-ε/2) < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have power : 2*(X:ℝ)^2/((m:ℝ)+1) ≤ 2*(X:ℝ)^(1+ε/2) := by
    apply (div_le_iff₀ (by positivity)).2
    calc
      _ = 2*(X:ℝ)^(1+ε/2)*(X:ℝ)^(1-ε/2) := by
        rw [mul_assoc, ← Real.rpow_add xp, show (1+ε/2)+(1-ε/2)=2 by ring]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left mhi.le (by positivity)
  apply (high_tail_le hX ml (Real.rpow_pos_of_pos xp (1+ε)) hτ (by positivity)).trans
  calc
    _ ≤ (X:ℝ)^a*(2*(X:ℝ)^(1+ε/2))^2 / ((X:ℝ)^(1+ε))^2 := by gcongr
    _ = _ := by
      apply (div_eq_iff (by positivity)).2
      rw [mul_pow, ← Real.rpow_mul_natCast xp.le, ← Real.rpow_mul_natCast xp.le]
      calc
        _ = 4*((X:ℝ)^a*(X:ℝ)^((1+ε/2)*(2:ℕ))) := by ring
        _ = _ := by
          rw [← Real.rpow_add xp, mul_assoc, ← Real.rpow_add xp]
          push_cast
          ring_nf

end RosetteSmallPrime
