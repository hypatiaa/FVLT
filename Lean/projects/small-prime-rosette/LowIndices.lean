import RosetteRH

noncomputable section
open Filter Finset RosetteTail RosetteSmallPrime.ClockFourth
open RHConnections.MertensCriterion RHConnections.ArithmeticFourierInversion
namespace RosetteSmallPrime

def lowWeight (X m d : ℕ) : ℝ := if d ≤ m then mertensCoefficient X d else 0

def lowIntensity (m : ℕ → ℕ) (X : ℕ) (t : ZMod (period X)) : ℝ :=
  ‖clock (support X) (frequency X) (lowWeight X (m X)) t‖^2

theorem singleton_prefix {X : ℕ} (hX : 1 ≤ X) (t : ZMod (period X)) :
    lowIntensity (fun _ => 1) X t = M X ^ 2 := by
  have h1 : 1 ∈ support X := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,hX⟩,by simp⟩
  unfold lowIntensity clock
  rw [Finset.sum_eq_single_of_mem 1 h1]
  · simp [lowWeight,coefficient_eq_M,frequency,index,Real.norm_eq_abs,sq_abs]
  · intro d hd hne
    have dp := (mem_Icc.mp (mem_filter.mp hd).1).1
    simp [lowWeight,show ¬d≤1 by omega]

private theorem mean_low {X : ℕ} (hX : 8 ≤ X) (m : ℕ → ℕ) :
    mean (lowIntensity m X) = ∑ d ∈ support X, lowWeight X (m X) d ^ 2 := by
  have hn : (period X : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (period X)
  simp only [mean,lowIntensity,ZMod.card,small_prime_second hX,mul_div_cancel_left₀ _ hn]

/-- Every prefix which keeps d=1 has an RH-equivalent loud-tick estimate, even a moving prefix.
    For m=1 the clock is constant and its intensity is M(X)². -/
theorem low_rarity_iff_RH (m : ℕ → ℕ) (hm : ∀ X, 1 ≤ X → 1 ≤ m X) :
    PolynomialRarity (fun X => tail (lowIntensity m X)) ↔ RiemannHypothesis := by
  let E (X : ℕ) := ∑ d ∈ support X, lowWeight X (m X) d ^ 2
  have hf (a : ℝ) (ha : 0 < a) : ∀ᶠ X : ℕ in atTop,
      mean (fun t => (lowIntensity m X t)^2) ≤ (X:ℝ)^a * (mean (lowIntensity m X))^2 := by
    filter_upwards [product_divisor_loss ha,eventually_ge_atTop 8] with X hk hX
    rw [mean_low hX]
    simpa only [mean, lowIntensity, ZMod.card, ← pow_mul] using
      fair_fourth_le hX (lowWeight X (m X)) _ hk
  have hme : EnergyGrowth E ↔ EnergyGrowth (fun X => mean (lowIntensity m X)) := by
    unfold EnergyGrowth
    apply forall_congr' ; intro ε
    apply forall_congr' ; intro _
    apply exists_congr ; intro K
    apply and_congr_right ; intro _
    apply Filter.eventually_congr
    filter_upwards [eventually_ge_atTop 8] with X hX
    rw [mean_low hX]
  rw [← growth_iff_rarity _ (fun X t => by exact sq_nonneg _) hf, ← hme]
  constructor
  · intro h
    apply riemannHypothesis_of_mertens
    apply mertensCancellation_of_natural_power_bounds
    apply mertens_of_one_mode _ h
    intro X hX
    have h1 : 1 ∈ support X := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,hX⟩,by simp⟩
    have s := single_le_sum (f:=fun d => lowWeight X (m X) d ^ 2) (fun _ _ => sq_nonneg _) h1
    simpa only [lowWeight,ite_eq_left (hm X hX),coefficient_eq_M,Nat.div_one,E] using s
  · intro h ε hε
    obtain ⟨K,hK,hb⟩ := core_growth_iff_RH.mpr h ε hε
    refine ⟨K,hK,?_⟩
    filter_upwards [hb] with X he
    apply le_trans _ he
    apply sum_le_sum
    intro d _
    by_cases hd : d ≤ m X <;> simp [lowWeight, hd, sq_nonneg]

end RosetteSmallPrime
