import EqualBudget
import DyadicCover

namespace AtlasLog.EqualMixed
open Finset MeasureTheory LowerEdgeTrilinear EqualBudget
noncomputable section

def band (W T : ℝ) : Set ℝ := {t | W ≤ |t| ∧ |t| ≤ T}
def freq (W T : ℝ) : Measure ℝ := volume.restrict (band W T)
private theorem band_meas (W T : ℝ) : MeasurableSet (band W T) :=
  (measurableSet_le measurable_const measurable_id.abs).inter
    (measurableSet_le measurable_id.abs measurable_const)
private theorem sub_band (W T : ℝ) : band W T ⊆ Set.Icc (-T) T := fun _ h => abs_le.mp h.2
private theorem finite_band (W T : ℝ) : IsFiniteMeasure (freq W T) := by
  constructor
  rw [freq, Measure.restrict_apply_univ]
  exact (measure_mono (sub_band W T)).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)

private theorem mass (W T : ℝ) (ht : 0 ≤ T) : (freq W T).real Set.univ ≤ 2*T := by
  rw [measureReal_def, freq, Measure.restrict_apply_univ]
  calc _ ≤ volume.real (Set.Icc (-T) T) := measureReal_mono (sub_band W T) (by simp [Real.volume_Icc])
       _ = _ := by rw [Real.volume_real_Icc_of_le (by linarith)]; ring

/-- Only the dyadic heights of one actual character polynomial on the band. -/
def PolynomialTail (N W Q P : ℝ) (a : ℕ → ℂ) : Prop :=
  ∀ (χ : Char12) (T : ℝ), Q ≤ T → T ≤ Q*W^4 → ∀ j : ℕ,
    (freq W T).real {t | (2:ℝ)^j ≤ ‖poly N a χ t‖} ≤ P*tail N T ((2:ℝ)^j)

/-- Finite coefficient majorant used solely to stop the dyadic sum. -/
def height (N : ℝ) (a : ℕ → ℂ) := ∑ n ∈ Ioc ⌊N⌋₊ ⌊2*N⌋₊, ‖a n‖

theorem height_bound (N : ℝ) (a : ℕ → ℂ) (χ : Char12) (t : ℝ) :
    ‖poly N a χ t‖ ≤ height N a := by
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro n hn
  have hp : 0<n := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1
  rw [norm_div, Complex.norm_natCast_cpow_of_pos hp]
  have h : ((1/2:ℂ)+Complex.I*(t:ℂ)).re = (1/2:ℝ) := by simp [Complex.mul_re]
  rw [h]
  exact (div_le_self (norm_nonneg _) (Real.one_le_rpow (by exact_mod_cast hp : (1:ℝ)≤n)
    (by norm_num))).trans (twist_norm χ a n)

private theorem poly_meas (N : ℝ) (a : ℕ → ℂ) (χ : Char12) :
    Measurable fun t => ‖poly N a χ t‖ := by unfold poly; fun_prop

/-- From three instances of the same one-polynomial large-values estimate, under
the existing high-frequency hypothesis. The result is the actual MixedMoment predicate. -/
theorem equal_mixed_of_tails (X W Q K P : ℝ) (J : ℕ) (a b v : ℕ → ℂ)
    (hx : 1≤X) (hw : 1≤W) (hq : 0<Q) (hk : 0≤K) (hp : 0≤P)
    (wmax : W ≤ X^(1/40000:ℝ)) (qmax : Q ≤ X^(247/600:ℝ))
    (ha : height (X^(1/3:ℝ)) a ≤ 2^J) (hb : height (X^(1/3:ℝ)) b ≤ 2^J)
    (hv : height (X^(1/3:ℝ)) v ≤ 2^J)
    (high : HighFrequency (X^(1/3:ℝ)) W Q K v)
    (at₁ : PolynomialTail (X^(1/3:ℝ)) W Q P a)
    (at₂ : PolynomialTail (X^(1/3:ℝ)) W Q P b)
    (vt : PolynomialTail (X^(1/3:ℝ)) W Q P v) :
    MixedMoment X (X^(1/3:ℝ)) (X^(1/3:ℝ)) (X^(1/3:ℝ)) W Q
      (2 + J*(3*P)*(4*K+8)) a b v := by
  intro χ T lo hi
  let N := X^(1/3:ℝ)
  let z := X^(1/12:ℝ)
  let w := W^(1/3:ℝ)
  let S := K*Real.sqrt N / w
  let F := fun (c : ℕ → ℂ) (t : ℝ) => ‖poly N c χ t‖
  let ν := freq W T
  have xp := zero_lt_one.trans_le hx
  have wp : 0 < w := Real.rpow_pos_of_pos (zero_lt_one.trans_le hw) _
  have zp : 1 ≤ z := Real.one_le_rpow hx (by norm_num)
  have ss : 0 ≤ S := div_nonneg (mul_nonneg hk (Real.sqrt_nonneg _)) wp.le
  have tp := hq.trans_le lo
  have : IsFiniteMeasure ν := finite_band W T
  have ae : ∀ᵐ t ∂ν, t ∈ band W T := ae_restrict_mem (band_meas W T)
  have bounds := DyadicCover.integral_cover ν (F a) (F b) (F v) J S
    (poly_meas ..) (poly_meas ..) (poly_meas ..) ss (by
      filter_upwards [ae] with t ht
      exact ⟨norm_nonneg _, norm_nonneg _, norm_nonneg _, (height_bound ..).trans ha,
        (height_bound ..).trans hb, (height_bound ..).trans hv, high χ t ht.1 (ht.2.trans hi)⟩)
  have scale := time_scale hx (zero_le_one.trans hw) wmax qmax
  let B := (T/Q)*Real.sqrt X/w
  have time : T*z ≤ B := by
    apply (le_div_iff₀ wp).2
    calc T*z*w = (T/Q)*(Q*z*w) := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left scale (div_nonneg tp.le hq.le)
  have base : T ≤ B := (le_mul_of_one_le_right tp.le zp).trans time
  have main : N*S ≤ K*B := by
    have eqn : N*S = K*(Real.sqrt X/w) := by
      dsimp [S]; rw [show N*(K*Real.sqrt N/w)=K*(N*Real.sqrt N/w) by ring, main_scale xp]
    rw [eqn]
    apply mul_le_mul_of_nonneg_left _ hk
    apply div_le_div_of_nonneg_right _ wp.le
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) ((one_le_div hq).2 lo)
  have rows (j : ℕ) : DyadicCover.weight j S *
      (ν.real {t | (2:ℝ)^j ≤ F a t} + ν.real {t | (2:ℝ)^j ≤ F b t} +
        ν.real {t | (2:ℝ)^j ≤ F v t}) ≤ 3*P*((4*K+8)*B) := by
    have first := at₁ χ T lo hi j
    have second := at₂ χ T lo hi j
    have third := vt χ T lo hi j
    have row := level_cost ((2:ℝ)^j) z S T (by positivity) (zero_le_one.trans zp) tp.le
    rw [fourth_length xp] at row
    have budget : DyadicCover.weight j S * tail N T ((2:ℝ)^j) ≤ (4*K+8)*B := by
      simp only [DyadicCover.weight, pow_succ (2:ℝ) j, mul_comm ((2:ℝ)^j) 2]
      apply row.trans
      linarith only [main, time]
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add first second) third)
      (DyadicCover.weight_nonneg j ss))
    calc _ = (3*P)*(DyadicCover.weight j S * tail N T ((2:ℝ)^j)) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left budget (by positivity)
  have total := bounds.trans (add_le_add (mass W T tp.le) (sum_le_sum fun j _ => rows j))
  simp only [sum_const, card_range, nsmul_eq_mul] at total
  simp only [norm_mul]
  change (∫ t, F a t * F b t * F v t ∂ν) ≤ _
  apply total.trans
  calc 2*T + J*(3*P*((4*K+8)*B)) ≤ 2*B + J*(3*P*((4*K+8)*B)) := by linarith only [base]
       _ = _ := by dsimp [B,w]; ring

end
end AtlasLog.EqualMixed
