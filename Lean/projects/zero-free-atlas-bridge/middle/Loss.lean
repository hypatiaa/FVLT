import Mathlib
namespace ZeroFreeAtlas
open Finset

noncomputable def correction (σ : ℝ) (s : Finset ℕ) :=
  ∏ p ∈ s, (1 - (p : ℝ) ^ (-σ))

theorem price (σ : ℝ) (lo : 0 < σ) (hi : σ ≤ 1)
    (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p) :
    0 < correction σ s ∧
    correction σ s * (1 + ∑ p ∈ s, 1 / (p : ℝ)) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp [correction]
  | @insert p s hn ih =>
    obtain ⟨ha,hb⟩ := ih (fun q h => hp q (mem_insert_of_mem h))
    have h : (1 : ℝ) < p := by exact_mod_cast (hp p (mem_insert_self _ _)).one_lt
    have ht := Real.rpow_lt_one_of_one_lt_of_neg h (neg_neg_of_pos lo)
    have hr : 1 / (p : ℝ) ≤ (p : ℝ) ^ (-σ) := by
      simpa [Real.rpow_neg_one, one_div] using
        Real.rpow_le_rpow_of_exponent_le h.le (show (-1 : ℝ) ≤ -σ by linarith)
    have he : correction σ (insert p s) = (1 - (p : ℝ) ^ (-σ)) * correction σ s :=
      prod_insert hn
    rw [he, sum_insert hn]
    refine ⟨mul_pos (sub_pos.mpr ht) ha, le_trans ?_ hb⟩
    rw [mul_comm _ (correction σ s), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ha.le
    have H : 0 ≤ ∑ q ∈ s, 1 / (q : ℝ) := by positivity
    have pos : 0 ≤ 1 / (p : ℝ) := by positivity
    nlinarith [mul_nonneg (pos.trans hr) (add_nonneg pos H)]

theorem no_floor (σ : ℝ) (lo : 0 < σ) (hi : σ ≤ 1) (c : ℝ) (hc : 0 < c) :
    ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) ∧ 0 < correction σ s ∧ correction σ s < c := by
  by_contra! bad
  apply not_summable_one_div_on_primes
  apply summable_of_sum_le (c := 1 / c)
  · intro n
    simp only [Pi.zero_apply, Set.indicator]
    split <;> positivity
  intro s
  let t := s.filter Nat.Prime
  have hp : ∀ p ∈ t, Nat.Prime p := fun _ h => (mem_filter.mp h).2
  obtain ⟨ha,hb⟩ := price σ lo hi t hp
  have he := bad t hp ha
  simp only [Set.indicator, Set.mem_ofPred_eq, ← Finset.sum_filter]
  change (∑ p ∈ t, 1 / (p : ℝ)) ≤ 1 / c
  have H : 0 ≤ ∑ p ∈ t, 1 / (p : ℝ) := by positivity
  rw [le_div_iff₀ hc]
  nlinarith [mul_le_mul_of_nonneg_right he H]

#print axioms no_floor
open DirichletCharacter
theorem small_principal (σ : ℝ) (lo : 0 < σ) (hi : σ < 1) (c : ℝ) (hc : 0 < c) :
    ∃ q : ℕ, ∃ _ : NeZero q, ‖LFunctionTrivChar q σ‖ < c := by
  let Z := ‖riemannZeta (σ : ℂ)‖
  have hz : 0 ≤ Z := norm_nonneg _
  obtain ⟨s,hp,ha,hb⟩ := no_floor σ lo hi.le (c / (Z+1)) (by positivity)
  let q := ∏ p ∈ s, p
  have hq : NeZero q := ⟨Finset.prod_ne_zero_iff.mpr fun p h => (hp p h).ne_zero⟩
  refine ⟨q,hq,?_⟩
  have hs : (σ : ℂ) ≠ 1 := by exact_mod_cast hi.ne
  have eq : LFunctionTrivChar q σ = (correction σ s : ℂ) * riemannZeta σ := by
    rw [LFunctionTrivChar_eq_mul_riemannZeta (N := q) hs, show q.primeFactors = s from Nat.primeFactors_prod hp]
    unfold correction
    rw [Complex.ofReal_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro p _
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cpow (by positivity),
      Complex.ofReal_natCast, Complex.ofReal_neg]
  rw [eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  rw [lt_div_iff₀ (by positivity : 0 < Z+1)] at hb
  change correction σ s * Z < c
  nlinarith

#print axioms small_principal
end ZeroFreeAtlas
