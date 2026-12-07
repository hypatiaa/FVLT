import FiniteConductorSectors
import FareyAnchorReindex
import FareyAnchorTwist

/-! The exact Farey block and all composite conductors feed the grouped primitive sieve. -/

namespace FareyAnchorSieve

open Finset FareyComposite
open scoped Classical
noncomputable section

/-- The actual sector convolution can be summed over the entire interval because
the character vanishes on nonunits. -/
theorem twistSum_eq_unfiltered {r : ℕ} (N g : ℕ) (ψ : DirichletCharacter ℂ r) :
    twistSum N g ψ = ∑ k ∈ Icc 1 (N/g), (mertens ((N/g)/k) : ℂ) * ψ (k : ZMod r) := by
  unfold twistSum
  rw [sum_filter]
  apply sum_congr rfl
  intro k _
  rw [Nat.div_div_eq_div_mul]
  by_cases hk : k.Coprime r
  · rw [if_pos hk]
  · rw [if_neg hk, ψ.map_nonunit (fun hu => hk ((ZMod.isUnit_iff_coprime _ _).mp hu)), mul_zero]

private theorem one_lt_conductor_of_odd {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (ho : χ.Odd) : 1 < χ.conductor := by
  by_contra! h
  have hn := χ.conductor_ne_zero
  have hsmall : χ.conductor = 1 := by omega
  have hneg : (-1 : ZMod χ.conductor) = 1 := by rw [hsmall]; decide
  have hl := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ.primitiveCharacter
    χ.conductor_dvd_level (a := (-1 : ℤ)) ⟨-1, 0, by simp⟩
  rw [χ.changeLevel_primitiveCharacter] at hl
  push_cast at hl
  rw [hneg, map_one, show χ (-1) = -1 from ho] at hl
  norm_num at hl

/-- Primitive coefficient energy at a single conductor before summing over characters. -/
def mertensTwistTerm (Z f : ℕ) (ξ : DirichletCharacter ℂ f) : ℝ :=
  ‖∑ m ∈ Icc 1 Z, (mertens (Z/m) : ℂ) * ξ (m : ZMod f)‖^2

/-- A pointwise conductor weight bound yields the finite block inequality with
all primitive and imprimitive sectors accounted for. `B` is a uniform bound
for the two divisor cardinality factors. -/
theorem block_le_grouped_sieve (N : ℕ) (block : Finset ℕ+)
    (hN : ∀ q ∈ block, (q : ℕ) ≤ N) {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hτ : ∀ n : ℕ, 0 < n → n ≤ N → (n.divisors.card : ℝ) ≤ B)
    (hweight : ∀ (f h : ℕ) [NeZero f] [NeZero (f*h)], 1 < f → 0 < h → f*h ≤ N →
      ∀ ξ : DirichletCharacter ℂ f, ξ.IsPrimitive →
        ‖characterWeight (ξ.changeLevel (show f ∣ f*h from dvd_mul_right f h))‖^2 ≤
          K / ((f : ℝ) * (h : ℝ)^2)) :
    (∑ q ∈ block, ((q : ℕ) : ℝ)⁻¹ * ∑ a : (ZMod (q : ℕ))ˣ, ‖rankError N a‖^2) ≤
      (B^2 * K) * groupedSieveEnergy (fun Z f =>
        ∑ᶠ ξ ∈ {χ : DirichletCharacter ℂ f | χ.IsPrimitive}, mertensTwistTerm Z f ξ) N := by
  let T (g h f : ℕ) (ξ : DirichletCharacter ℂ f) : ℝ :=
    (∑ d ∈ h.divisors, mertensTwistTerm ((N/g)/d) f ξ) / ((f : ℝ) * (h : ℝ)^2)
  have hu (Z f : ℕ) (ξ : DirichletCharacter ℂ f) : 0 ≤ mertensTwistTerm Z f ξ := sq_nonneg _
  have hT (g h f : ℕ) (ξ : DirichletCharacter ℂ f) : 0 ≤ T g h f ξ := by
    unfold T
    exact div_nonneg (sum_nonneg (fun d _ => hu ((N/g)/d) f ξ)) (by positivity)
  have hsector (q : ℕ+) (hq : q ∈ block) (χ : DirichletCharacter ℂ (q : ℕ))
      (hodd : χ.Odd) (g : ℕ) (hg : g ∈ ((q : ℕ)/χ.conductor).divisors) :
      ‖sectorAmplitude N g χ‖^2 ≤ (B*K) *
        T g (((q : ℕ)/g)/χ.conductor) χ.conductor χ.primitiveCharacter := by
    let f := χ.conductor
    let h := (((q : ℕ)/g)/f)
    obtain ⟨hg₀, hh₀, hf₀, hqeq⟩ := supported_sector_coordinates q.property χ.conductor_dvd_level hg
    have hgh : g * (f*h) = (q : ℕ) := by
      calc
        g * (f*h) = g * h * f := by ac_rfl
        _ = (q : ℕ) := hqeq
    have hfhN : f*h ≤ N := by
      apply (Nat.le_mul_of_pos_left _ hg₀).trans
      rw [hgh]
      exact hN q hq
    let _ : NeZero f := ⟨hf₀.ne'⟩
    let _ : NeZero (f*h) := ⟨(Nat.mul_pos hf₀ hh₀).ne'⟩
    let ξ := χ.primitiveCharacter
    let ψ := ξ.changeLevel (show f ∣ f*h from dvd_mul_right f h)
    have hw := hweight f h (one_lt_conductor_of_odd χ hodd) hh₀ hfhN ξ χ.primitiveCharacter_isPrimitive
    have hhN : h ≤ N := (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans (hN q hq))
    have htw : ‖twistSum N g ψ‖^2 ≤ B * ∑ d ∈ h.divisors, mertensTwistTerm ((N/g)/d) f ξ := by
      rw [twistSum_eq_unfiltered]
      refine (sum_lifted_mertens_twist_norm_sq_le hh₀ ξ (N/g) mertens).trans ?_
      exact mul_le_mul_of_nonneg_right (hτ h hh₀ hhN) (sum_nonneg fun d _ => hu ((N/g)/d) f ξ)
    rw [sectorAmplitude_of_conductor N g hg₀ hgh χ (dvd_mul_right f h), norm_mul, mul_pow]
    calc
      _ ≤ (K / ((f : ℝ) * (h : ℝ)^2)) *
          (B * ∑ d ∈ h.divisors, mertensTwistTerm ((N/g)/d) f ξ) :=
        mul_le_mul hw htw (sq_nonneg _) (by positivity)
      _ = (B*K) * T g h f ξ := by dsimp [T]; ring
  calc
    _ ≤ ∑ q ∈ block, (((q : ℕ).totient : ℝ) / (q : ℕ)) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (q : ℕ))).filter DirichletCharacter.Odd,
          sectorBudget N χ := block_le_sectorBudget N block hN
    _ ≤ ∑ q ∈ block, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (q : ℕ))).filter DirichletCharacter.Odd,
        ∑ g ∈ ((q : ℕ)/χ.conductor).divisors,
          (B^2*K) * T g (((q : ℕ)/g)/χ.conductor) χ.conductor χ.primitiveCharacter := by
      apply sum_le_sum
      intro q hq
      have hφ : (((q : ℕ).totient : ℝ) / (q : ℕ)) ≤ 1 := by
        apply (div_le_one (by exact_mod_cast q.property)).mpr
        exact_mod_cast Nat.totient_le (q : ℕ)
      refine (mul_le_of_le_one_left (sum_nonneg (fun _ _ => by unfold sectorBudget; positivity)) hφ).trans ?_
      apply sum_le_sum
      intro χ hχ
      have hcpos : 0 < (q : ℕ)/χ.conductor :=
        Nat.div_pos (Nat.le_of_dvd q.property χ.conductor_dvd_level) (Nat.pos_of_ne_zero χ.conductor_ne_zero)
      have hcN : (q : ℕ)/χ.conductor ≤ N := (Nat.div_le_self _ _).trans (hN q hq)
      unfold sectorBudget
      calc
        _ ≤ B * ∑ g ∈ ((q : ℕ)/χ.conductor).divisors, ‖sectorAmplitude N g χ‖^2 :=
          mul_le_mul_of_nonneg_right (hτ _ hcpos hcN) (sum_nonneg fun _ _ => sq_nonneg _)
        _ ≤ B * ∑ g ∈ ((q : ℕ)/χ.conductor).divisors,
            (B*K) * T g (((q : ℕ)/g)/χ.conductor) χ.conductor χ.primitiveCharacter :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun g hg => hsector q hq χ (mem_filter.mp hχ).2 g hg) hB
        _ = _ := by
          rw [mul_sum]
          apply sum_congr rfl
          intro g _
          ring
    _ = (B^2*K) * ∑ q ∈ block,
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (q : ℕ))).filter DirichletCharacter.Odd,
          ∑ g ∈ ((q : ℕ)/χ.conductor).divisors,
            T g (((q : ℕ)/g)/χ.conductor) χ.conductor χ.primitiveCharacter := by simp_rw [mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) hK)
      rw [← sum_reindexed_sieve_terms N mertensTwistTerm]
      exact supported_sector_reindex_le N block hN T hT

end
end FareyAnchorSieve
