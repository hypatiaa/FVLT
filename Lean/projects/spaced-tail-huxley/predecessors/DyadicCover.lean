import Mathlib

open MeasureTheory
open scoped BigOperators

namespace AtlasLog.DyadicCover

/-- Upper bound for the product on a dyadic bin when the third factor is at most S. -/
noncomputable def weight (j : ℕ) (S : ℝ) : ℝ :=
  min (((2 : ℝ) ^ (j + 1)) ^ 3) (((2 : ℝ) ^ (j + 1)) ^ 2 * S)

theorem weight_nonneg (j : ℕ) {S : ℝ} (hS : 0 ≤ S) : 0 ≤ weight j S := by
  unfold weight
  exact le_min (by positivity) (by positivity)

private noncomputable def hit (j : ℕ) (x : ℝ) : ℝ :=
  if (2 : ℝ) ^ j ≤ x then 1 else 0

private theorem hit_nonneg (j : ℕ) (x : ℝ) : 0 ≤ hit j x := by
  unfold hit
  split <;> norm_num

private theorem reaches (j : ℕ) (x y z : ℝ)
    (h : ¬ (x ≤ (2 : ℝ)^j ∧ y ≤ (2 : ℝ)^j ∧ z ≤ (2 : ℝ)^j)) :
    1 ≤ hit j x + hit j y + hit j z := by
  by_cases hx : (2 : ℝ)^j ≤ x
  · rw [show hit j x = 1 by simp [hit, hx]]
    linarith [hit_nonneg j y, hit_nonneg j z]
  by_cases hy : (2 : ℝ)^j ≤ y
  · rw [show hit j y = 1 by simp [hit, hy]]
    linarith [hit_nonneg j x, hit_nonneg j z]
  have hz : (2 : ℝ)^j ≤ z := by
    by_contra! hn
    exact h ⟨le_of_lt (lt_of_not_ge hx), le_of_lt (lt_of_not_ge hy), hn.le⟩
  rw [show hit j z = 1 by simp [hit, hz]]
  linarith [hit_nonneg j x, hit_nonneg j y]

private theorem pointwise (x y z S : ℝ)
    (hy0 : 0 ≤ y) (hz0 : 0 ≤ z) (hS : 0 ≤ S) (hzS : z ≤ S)
    (J : ℕ) :
    x ≤ (2 : ℝ)^J → y ≤ (2 : ℝ)^J → z ≤ (2 : ℝ)^J →
    x * y * z ≤ 1 + ∑ j ∈ Finset.range J, weight j S * (hit j x + hit j y + hit j z) := by
  induction J with
  | zero =>
    simp only [pow_zero, Finset.range_zero, Finset.sum_empty, add_zero]
    intro hx hy hz
    have hxy : x * y ≤ 1 := by simpa using mul_le_mul hx hy hy0 (by norm_num : (0:ℝ) ≤ 1)
    simpa using mul_le_mul hxy hz hz0 (by norm_num : (0:ℝ) ≤ 1)
  | succ j ih =>
    intro hx hy hz
    rw [Finset.sum_range_succ]
    have hw := weight_nonneg j hS
    have hterm (k : ℕ) : 0 ≤ weight k S * (hit k x + hit k y + hit k z) :=
      mul_nonneg (weight_nonneg k hS) (add_nonneg (add_nonneg (hit_nonneg k x)
        (hit_nonneg k y)) (hit_nonneg k z))
    by_cases hsmall : x ≤ (2 : ℝ)^j ∧ y ≤ (2 : ℝ)^j ∧ z ≤ (2 : ℝ)^j
    · linarith [ih hsmall.1 hsmall.2.1 hsmall.2.2, hterm j]
    have hsum := Finset.sum_nonneg (s := Finset.range j) (fun k _ => hterm k)
    have hpow : 0 ≤ (2 : ℝ)^(j+1) := by positivity
    have hxy := mul_le_mul hx hy hy0 hpow
    have hsquare := mul_nonneg hpow hpow
    have hprod : x * y * z ≤ weight j S := by
      apply le_min
      · calc
          _ ≤ _ := mul_le_mul hxy hz hz0 hsquare
          _ = _ := by ring
      · calc
          _ ≤ _ := mul_le_mul hxy hzS hz0 hsquare
          _ = _ := by ring
    have hlarge := mul_le_mul_of_nonneg_left (reaches j x y z hsmall) hw
    rw [mul_one] at hlarge
    linarith

private theorem hit_indicator {α : Type*} (j : ℕ) (f : α → ℝ) :
    (fun t => hit j (f t)) =
      ({t | (2 : ℝ)^j ≤ f t} : Set α).indicator (fun _ => (1 : ℝ)) := by
  classical
  funext t
  by_cases h : (2 : ℝ)^j ≤ f t <;> simp [hit, Set.indicator, h]

private theorem integrable_hit {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] (j : ℕ) {f : α → ℝ} (hf : Measurable f) :
    Integrable (fun t => hit j (f t)) ν := by
  classical
  have hs : MeasurableSet {t | (2 : ℝ)^j ≤ f t} := measurableSet_le measurable_const hf
  rw [hit_indicator]
  exact (integrable_const (μ := ν) (1 : ℝ)).indicator hs

private theorem integral_hit {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] (j : ℕ) {f : α → ℝ} (hf : Measurable f) :
    (∫ t, hit j (f t) ∂ν) = ν.real {t | (2 : ℝ)^j ≤ f t} := by
  classical
  have hs : MeasurableSet {t | (2 : ℝ)^j ≤ f t} := measurableSet_le measurable_const hf
  rw [hit_indicator, integral_indicator hs]
  simp [Measure.real]

/-- Integral of three nonnegative bounded factors in terms of their separate level sets.
The finite measure can be the restriction of Lebesgue measure to a frequency band. -/
theorem integral_cover {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν]
    (f g v : α → ℝ) (J : ℕ) (S : ℝ)
    (hf : Measurable f) (hg : Measurable g) (hv : Measurable v) (hS : 0 ≤ S)
    (hb : ∀ᵐ t ∂ν, 0 ≤ f t ∧ 0 ≤ g t ∧ 0 ≤ v t ∧ f t ≤ 2^J ∧ g t ≤ 2^J ∧
      v t ≤ 2^J ∧ v t ≤ S) :
    (∫ t, f t * g t * v t ∂ν) ≤ ν.real Set.univ +
      ∑ j ∈ Finset.range J, weight j S * (ν.real {t | (2 : ℝ)^j ≤ f t} +
        ν.real {t | (2 : ℝ)^j ≤ g t} + ν.real {t | (2 : ℝ)^j ≤ v t}) := by
  classical
  let row (j : ℕ) (t : α) := weight j S * (hit j (f t) + hit j (g t) + hit j (v t))
  have hi (j : ℕ) : Integrable (row j) ν :=
    (((integrable_hit ν j hf).add (integrable_hit ν j hg)).add
      (integrable_hit ν j hv)).const_mul (weight j S)
  have hrow (j : ℕ) : (∫ t, row j t ∂ν) = weight j S *
      (ν.real {t | (2 : ℝ)^j ≤ f t} + ν.real {t | (2 : ℝ)^j ≤ g t} +
        ν.real {t | (2 : ℝ)^j ≤ v t}) := by
    dsimp only [row]
    have hfg : Integrable (fun t => hit j (f t) + hit j (g t)) ν :=
      (integrable_hit ν j hf).add (integrable_hit ν j hg)
    rw [integral_const_mul, integral_add hfg (integrable_hit ν j hv),
      integral_add (integrable_hit ν j hf) (integrable_hit ν j hg),
      integral_hit ν j hf, integral_hit ν j hg, integral_hit ν j hv]
  have hiSum := integrable_finsetSum (Finset.range J) (fun j _ => hi j)
  have hiCover : Integrable (fun t => 1 + ∑ j ∈ Finset.range J, row j t) ν :=
    (integrable_const (μ := ν) (1 : ℝ)).add hiSum
  have hp : ∀ᵐ t ∂ν, f t * g t * v t ≤ 1 + ∑ j ∈ Finset.range J, row j t := by
    filter_upwards [hb] with t h
    obtain ⟨_, hg0, hv0, hfJ, hgJ, hvJ, hvS⟩ := h
    exact pointwise _ _ _ _ hg0 hv0 hS hvS J hfJ hgJ hvJ
  have hiProd : Integrable (fun t => f t * g t * v t) ν := by
    apply hiCover.mono' ((hf.mul hg).mul hv).aestronglyMeasurable
    filter_upwards [hb, hp] with t h hpt
    change ‖f t * g t * v t‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg h.1 h.2.1) h.2.2.1)]
    exact hpt
  calc
    _ ≤ _ := integral_mono_ae hiProd hiCover hp
    _ = _ := by
      rw [integral_add (integrable_const (μ := ν) (1 : ℝ)) hiSum,
        integral_finsetSum _ (fun j _ => hi j)]
      simp [hrow, Measure.real]

end AtlasLog.DyadicCover
