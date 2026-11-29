import Mathlib

/-! Strict upper tails of squared magnitude on a finite uniform clock. -/
namespace RosetteTail
open Finset
variable {ι : Type*} [Fintype ι] [Nonempty ι]

noncomputable def mean (f : ι → ℝ) : ℝ := (∑ i, f i) / Fintype.card ι

noncomputable def hit (y : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  if t < y i then 1 else 0

noncomputable def tail (y : ι → ℝ) (t : ℝ) := mean (hit y t)

private theorem card_pos : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
private theorem mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (le_of_lt card_pos)

private theorem affine (a b k : ℝ) (f g : ι → ℝ) :
    mean (fun i => a*f i + b*g i + k) = a*mean f + b*mean g + k := by
  simp only [mean, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp [ne_of_gt (card_pos (ι:=ι))]


theorem markov {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i) {T : ℝ} (hT : 0 < T) :
    tail y T ≤ mean y / T := by
  apply (le_div_iff₀ hT).2
  have h := mono (f:=fun i => T * hit y T i + 0*y i + 0) (g:=y) (by
    intro i
    by_cases hi : T < y i
    · simpa [hit, hi] using hi.le
    · simpa [hit, hi] using hy i)
  rw [affine] at h
  simpa [tail, mul_comm] using h

private theorem shifted {y : ι → ℝ} {u T : ℝ} (hu : u < T) :
    (T-u)^2 * tail y T ≤ mean (fun i => y i ^ 2) - 2*u*mean y + u^2 := by
  have h := mono (f:=fun i => (T-u)^2*hit y T i + 0*y i + 0)
    (g:=fun i => 1*y i^2 + (-2*u)*y i + u^2) (by
      intro i
      by_cases hi : T < y i
      · simp only [hit, ite_eq_left hi, mul_one, zero_mul, add_zero, one_mul]
        nlinarith [mul_nonneg (sub_nonneg.mpr hi.le) (show 0 ≤ y i + T - 2*u by linarith)]
      · simp only [hit, ite_eq_right hi, mul_zero, zero_mul, add_zero, one_mul]
        nlinarith [sq_nonneg (y i-u)])
  rw [affine,affine] at h
  simpa [tail, sub_eq_add_neg] using h

theorem variance_nonneg (y : ι → ℝ) : 0 ≤ mean (fun i => y i^2) - (mean y)^2 := by
  have h := mono (f:=fun i => 0*y i + 0*y i + 0)
    (g:=fun i => 1*y i^2 + (-2 * mean y)*y i + (mean y)^2) (by
      intro i
      nlinarith [sq_nonneg (y i-mean y)])
  rw [affine,affine] at h
  linarith only [h, show (mean y)*(mean y)=(mean y)^2 by ring]

theorem cantelli {y : ι → ℝ} {T : ℝ} (h : mean y < T) :
    let V := mean (fun i => y i^2) - (mean y)^2
    tail y T ≤ V / (V + (T-mean y)^2) := by
  dsimp only
  let d := T-mean y
  let v := mean (fun i => y i^2) - (mean y)^2
  have hd : 0 < d := sub_pos.mpr h
  have hv : 0 ≤ v := variance_nonneg _
  have hden : 0 < v+d^2 := by positivity
  let u := mean y - v/d
  have hu : u < T := lt_of_le_of_lt (sub_le_self _ (div_nonneg hv hd.le)) h
  have H := shifted (y:=y) hu
  change tail y T ≤ v / (v+d^2)
  apply (le_div_iff₀ hden).2
  have he : mean (fun i => y i^2) = v + (mean y)^2 := by dsimp [v]; ring
  have ht : T = d + mean y := by dsimp [d]; ring
  rw [he,ht] at H
  dsimp [u] at H
  field_simp [ne_of_gt hd] at H
  rw [show tail y (d+mean y) = tail y T from congrArg (tail y) ht.symm] at H
  apply le_of_mul_le_mul_right (a:=v+d^2) _ hden
  nlinarith only [H]

/-- Lower tail witness from the first and second moments of the nonnegative observable. -/
theorem paley_product {y : ι → ℝ} {T : ℝ} (hT : 0 ≤ T) (h : T < mean y) :
    (mean y-T)^2 ≤ mean (fun i => y i^2) * tail y T := by
  let P := tail y T
  let F := mean (fun i => y i^2)
  have aux (r : ℝ) (hr : 0 ≤ r) : 2*r*(mean y-T) ≤ F+r^2*P := by
    have H := mono (f:=fun i => (2*r)*y i + 0*y i + 0)
      (g:=fun i => 1*y i^2 + r^2*hit y T i + 2*r*T) (by
        intro i
        by_cases hi : T < y i
        · simp only [hit, ite_eq_left hi, mul_one, zero_mul, add_zero, one_mul]
          nlinarith [sq_nonneg (y i-r), mul_nonneg hr hT]
        · simp only [hit, ite_eq_right hi, mul_zero, add_zero, one_mul, zero_mul]
          nlinarith [mul_nonneg hr (sub_nonneg.mpr (le_of_not_gt hi)),sq_nonneg (y i)])
    rw [affine,affine] at H
    dsimp [F,P,tail]
    linarith
  have hd : 0 < mean y-T := sub_pos.mpr h
  have hF : 0 < F := by
    have H := variance_nonneg y
    change 0 < mean (fun i => y i^2)
    nlinarith [sq_pos_of_pos (show 0 < mean y by linarith)]
  have H := aux (F/(mean y-T)) (by positivity)
  field_simp [ne_of_gt hd] at H
  change _ ≤ F*P

  nlinarith only [H]
open Filter
/-- Energy growth and strict-tail polynomial rarity for a family of finite clocks. -/
def EnergyGrowth (E : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, E n ≤ K*(n:ℝ)^(1+ε)

def PolynomialRarity (p : ℕ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧
    ∀ᶠ n : ℕ in atTop, p n ((n:ℝ)^(1+ε)) ≤ K*(n:ℝ)^(-c)

/-- The only moment assumption is subpower fourth/second-moment-square loss.
    The finite clock, observable, and strict superlevel event are shared in both directions. -/
theorem growth_iff_rarity {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
    (y : ∀ n, I n → ℝ) (hy : ∀ n i, 0 ≤ y n i)
    (hfour : ∀ a : ℝ, 0 < a → ∀ᶠ n : ℕ in atTop,
      mean (fun i => (y n i)^2) ≤ (n:ℝ)^a*(mean (y n))^2) :
    EnergyGrowth (fun n => mean (y n)) ↔ PolynomialRarity (fun n => tail (y n)) := by
  constructor
  · intro hg ε hε
    obtain ⟨K,hK,h⟩ := hg (ε/2) (by linarith)
    refine ⟨ε/2,by linarith,K,hK,?_⟩
    filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
    have nx : (0:ℝ) < n := by exact_mod_cast hn1
    have ht : 0 < (n:ℝ)^(1+ε) := Real.rpow_pos_of_pos nx _
    refine (markov (hy n) ht).trans ((div_le_iff₀ ht).2 ?_)
    rw [mul_assoc, ← Real.rpow_add nx, show -(ε/2)+(1+ε)=1+ε/2 by ring]
    exact hn
  · intro hr ε hε
    obtain ⟨c,hc,K,hK,hp⟩ := hr ε hε
    have ha : 0 < c/2 := by linarith
    have grows : Tendsto (fun n : ℕ => (n:ℝ)^(c/2)) atTop atTop :=
      (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
    refine ⟨2,by norm_num,?_⟩
    filter_upwards [hfour (c/2) ha, hp, grows.eventually_gt_atTop (4*K),
      eventually_ge_atTop 1] with n hf hp hk hn
    have nx : (0:ℝ)< n := by exact_mod_cast hn
    let E := mean (y n)
    let F := mean (fun i => y n i^2)
    let T := (n:ℝ)^(1+ε)
    let P := tail (y n) T
    change E ≤ 2*T
    by_contra! bad
    have ht : 0 < T := Real.rpow_pos_of_pos nx _
    have hE : 0 < E := by linarith
    have hP : 0 ≤ P := by
      unfold P tail mean
      exact div_nonneg (Finset.sum_nonneg fun i _ => by unfold hit; split <;> norm_num)
        (Nat.cast_nonneg _)
    have H : (E-T)^2 ≤ F*P := paley_product ht.le (by change T<E; linarith)
    have hB : F*P ≤ (n:ℝ)^(c/2)*E^2*(K*(n:ℝ)^(-c)) :=
      mul_le_mul hf hp hP (by positivity)
    have hprod : (n:ℝ)^(c/2)*(n:ℝ)^(-c) = ((n:ℝ)^(c/2))⁻¹ := by
      rw [← Real.rpow_add nx, show c/2 + -c = -(c/2) by ring, Real.rpow_neg nx.le]
    have hub : F*P ≤ E^2*(K/((n:ℝ)^(c/2))) := by
      convert hB using 1
      rw [div_eq_mul_inv, ← hprod]
      ring
    have frac : K/((n:ℝ)^(c/2)) < 1/4 := (div_lt_iff₀ (Real.rpow_pos_of_pos nx _)).2 (by linarith)
    have small := hub.trans_lt (mul_lt_mul_of_pos_left frac (sq_pos_of_pos hE))
    nlinarith [mul_pos (show 0 < E-2*T by linarith) (show 0 < 3*E-2*T by linarith)]
end RosetteTail
