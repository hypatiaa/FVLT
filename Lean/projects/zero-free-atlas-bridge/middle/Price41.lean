import Endpoint41
import Count
open Finset
namespace Endpoint
open PrimitiveAtlas

theorem price_floor (X : ℕ) :
    ((live X).card : ℝ) ≤ (∏ p ∈ through X, cost p) * Real.sqrt X := by
  let F (s : Finset ℕ) := ∏ i ∈ s, (Real.sqrt i)⁻¹
  have lower : (∑ s ∈ (through X).powerset, F s) ≤ ∏ p ∈ through X, cost p := by
    unfold F
    rw [← prod_one_add]
    apply prod_le_prod₀
    · intros; positivity
    intro p hp
    have gt : 1 < Real.sqrt p := by
      have e : (1 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
      simpa using Real.sqrt_lt_sqrt (by norm_num) e
    unfold cost
    rw [inv_eq_one_div]
    apply add_le_add le_rfl
    rw [div_le_div_iff₀ (by linarith : 0 < Real.sqrt p) (by linarith : 0 < Real.sqrt p - 1)]
    linarith
  have inj : Set.InjOn Nat.primeFactors (live X) := by
    intro i hi j hj e
    have a := Nat.prod_primeFactors_of_squarefree (mem_filter.mp hi).2
    have b := Nat.prod_primeFactors_of_squarefree (mem_filter.mp hj).2
    rw [e,b] at a
    exact a.symm
  have sub : (live X).image Nat.primeFactors ⊆ (through X).powerset := by
    intro s hs
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hs
    apply mem_powerset.mpr
    intro p hp
    have u := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hn).1).1).2
    exact mem_filter.mpr ⟨mem_range.mpr (by have := Nat.le_of_mem_primeFactors hp;omega),
      Nat.prime_of_mem_primeFactors hp⟩
  have le := (sum_le_sum_of_subset_of_nonneg (f := F) sub
    (by intros;unfold F;positivity)).trans lower
  rw [sum_image inj] at le
  apply le_trans _ (mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg _))
  rw [sum_mul]
  rw [show ((live X).card : ℝ) = ∑ _n ∈ live X, (1:ℝ) by simp]
  apply sum_le_sum
  intro n hn
  obtain ⟨hs,hf⟩ := mem_filter.mp hn
  obtain ⟨l,u⟩ := mem_Ioc.mp (mem_filter.mp hs).1
  have z : 0 < n := by omega
  have eq : (∏ i ∈ n.primeFactors, (i : ℝ)) = n := by
    rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hf]
  unfold F
  rw [prod_inv_distrib,← Real.sqrt_prod _ (by intros;positivity),eq,
    le_inv_mul_iff₀ (by positivity : 0 < Real.sqrt n),mul_one]
  exact Real.sqrt_le_sqrt (by exact_mod_cast u)

theorem linear_price (m : ℕ) :
    (12*m : ℝ)/24 ≤ (∏ p ∈ through (12*m), cost p) * Real.sqrt ↑(12*m : ℕ) :=
  (density m).trans (price_floor _)
#print axioms linear_price
end Endpoint
