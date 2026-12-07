import FareyAnchorSummation
import Mathlib

/-! Reindex supported Farey sectors by the primitive character and the two extra levels. -/

namespace FareyAnchorSieve

open Finset
open scoped Classical
noncomputable section

private def primitiveFinset (f : ℕ) : Finset (DirichletCharacter ℂ f) :=
  if hf : f = 0 then ∅ else
    letI : NeZero f := ⟨hf⟩
    univ.filter DirichletCharacter.IsPrimitive

private theorem mem_primitiveFinset {f : ℕ} (hf : f ≠ 0) (ξ : DirichletCharacter ℂ f) :
    ξ ∈ primitiveFinset f ↔ ξ.IsPrimitive := by
  let _ : NeZero f := ⟨hf⟩
  simp [primitiveFinset, hf]

private theorem sum_primitiveFinset {f : ℕ} (hf : f ≠ 0) (a : DirichletCharacter ℂ f → ℝ) :
    (∑ ξ ∈ primitiveFinset f, a ξ) = ∑ᶠ ξ ∈ {χ : DirichletCharacter ℂ f | χ.IsPrimitive}, a ξ := by
  let _ : NeZero f := ⟨hf⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  apply sum_congr _ (fun _ _ => rfl)
  ext ξ
  simp [mem_primitiveFinset hf]

private abbrev Source := Σ q : ℕ+, Σ _χ : DirichletCharacter ℂ (q : ℕ), ℕ
private abbrev Target := Σ _g : ℕ, Σ _h : ℕ, Σ f : ℕ, DirichletCharacter ℂ f

private def source (block : Finset ℕ+) : Finset Source :=
  block.sigma fun q => (univ.filter DirichletCharacter.Odd).sigma fun χ =>
    ((q : ℕ) / χ.conductor).divisors

private def target (N : ℕ) : Finset Target :=
  (Icc 1 N).sigma fun g => (Icc 1 N).sigma fun h => (Icc 1 (N/(g*h))).sigma primitiveFinset

private def indexSector (x : Source) : Target :=
  ⟨x.2.2, ((x.1 : ℕ) / x.2.2) / x.2.1.conductor, x.2.1.conductor, x.2.1.primitiveCharacter⟩

theorem supported_sector_coordinates {q f g : ℕ} (hq : 0 < q) (hfq : f ∣ q)
    (hg : g ∈ (q/f).divisors) :
    0 < g ∧ 0 < (q/g)/f ∧ 0 < f ∧ g * ((q/g)/f) * f = q := by
  have hf : 0 < f := Nat.pos_of_dvd_of_pos hfq hq
  have hgd : g ∣ q/f := Nat.dvd_of_mem_divisors hg
  have hgpos : 0 < g := Nat.pos_of_mem_divisors hg
  have hh : (q/g)/f = (q/f)/g := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm g f]
  rw [hh]
  exact ⟨hgpos, Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2) hgd) hgpos,
    hf, by rw [Nat.mul_div_cancel' hgd, Nat.div_mul_cancel hfq]⟩

private theorem same_lift_of_heq {q f f' : ℕ} {χ : DirichletCharacter ℂ f}
    {ψ : DirichletCharacter ℂ f'} (h : f = f') (hχ : HEq χ ψ) (hf : f ∣ q) (hf' : f' ∣ q) :
    χ.changeLevel hf = ψ.changeLevel hf' := by
  subst f'
  cases eq_of_heq hχ
  rfl

private theorem eq_of_primitive_sigma {q : ℕ} {χ ψ : DirichletCharacter ℂ q}
    (h : (⟨χ.conductor, χ.primitiveCharacter⟩ : Σ f, DirichletCharacter ℂ f) =
      ⟨ψ.conductor, ψ.primitiveCharacter⟩) : χ = ψ := by
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.mp h
  exact χ.changeLevel_primitiveCharacter.symm.trans
    ((same_lift_of_heq h₁ h₂ χ.conductor_dvd_level ψ.conductor_dvd_level).trans
      ψ.changeLevel_primitiveCharacter)

private theorem indexSector_injOn (block : Finset ℕ+) : Set.InjOn indexSector (source block) := by
  intro x hx y hy e
  obtain ⟨q, χ, g⟩ := x
  obtain ⟨q', ψ, g'⟩ := y
  have hxg : g ∈ ((q : ℕ)/χ.conductor).divisors := (mem_sigma.mp (mem_sigma.mp hx).2).2
  have hyg : g' ∈ ((q' : ℕ)/ψ.conductor).divisors := (mem_sigma.mp (mem_sigma.mp hy).2).2
  obtain ⟨_, _, _, hxq⟩ := supported_sector_coordinates q.property χ.conductor_dvd_level hxg
  obtain ⟨_, _, _, hyq⟩ := supported_sector_coordinates q'.property ψ.conductor_dvd_level hyg
  have hq : q = q' := Subtype.ext (hxq.symm.trans <|
    (congrArg (fun t : Target => t.1 * t.2.1 * t.2.2.1) e).trans hyq)
  subst q'
  have hg : g = g' := congrArg (fun t : Target => t.1) e
  have hχ : χ = ψ := eq_of_primitive_sigma (congrArg (fun t : Target => t.2.2) e)
  subst g'
  subst ψ
  rfl

private theorem indexSector_mapsTo {N : ℕ} {block : Finset ℕ+}
    (hN : ∀ q ∈ block, (q : ℕ) ≤ N) : Set.MapsTo indexSector (source block) (target N) := by
  intro x hx
  obtain ⟨q, χ, g⟩ := x
  have hq := hN q (mem_sigma.mp hx).1
  have hg : g ∈ ((q : ℕ)/χ.conductor).divisors := (mem_sigma.mp (mem_sigma.mp hx).2).2
  obtain ⟨hg₀, hh₀, hf₀, hqeq⟩ := supported_sector_coordinates q.property χ.conductor_dvd_level hg
  let h := ((q : ℕ)/g)/χ.conductor
  have hgN : g ≤ N := (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2)
    (Nat.dvd_of_mem_divisors hg)).trans ((Nat.div_le_self _ _).trans hq)
  have hhN : h ≤ N := (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hq)
  have hfN : χ.conductor ≤ N / (g*h) := (Nat.le_div_iff_mul_le (Nat.mul_pos hg₀ hh₀)).mpr
    (by rw [mul_comm, hqeq]; exact hq)
  exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hg₀, hgN⟩,
    mem_sigma.mpr ⟨mem_Icc.mpr ⟨hh₀, hhN⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hf₀, hfN⟩,
      (mem_primitiveFinset hf₀.ne' _).mpr χ.primitiveCharacter_isPrimitive⟩⟩⟩

/-- Each supported sector maps injectively to its two extra levels and its
primitive character. Relaxing to all primitive characters can only enlarge
the sum of a nonnegative term. -/
theorem supported_sector_reindex_le (N : ℕ) (block : Finset ℕ+)
    (hN : ∀ q ∈ block, (q : ℕ) ≤ N)
    (term : (g h f : ℕ) → DirichletCharacter ℂ f → ℝ)
    (hterm : ∀ g h f ξ, 0 ≤ term g h f ξ) :
    (∑ q ∈ block, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (q : ℕ))).filter DirichletCharacter.Odd,
      ∑ g ∈ ((q : ℕ)/χ.conductor).divisors,
        term g (((q : ℕ)/g)/χ.conductor) χ.conductor χ.primitiveCharacter) ≤
      ∑ g ∈ Icc 1 N, ∑ h ∈ Icc 1 N, ∑ f ∈ Icc 1 (N/(g*h)),
        ∑ᶠ ξ ∈ {χ : DirichletCharacter ℂ f | χ.IsPrimitive}, term g h f ξ := by
  let T (x : Target) : ℝ := term x.1 x.2.1 x.2.2.1 x.2.2.2
  have hsource : (∑ x ∈ source block, T (indexSector x)) =
      ∑ q ∈ block, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (q : ℕ))).filter DirichletCharacter.Odd,
        ∑ g ∈ ((q : ℕ)/χ.conductor).divisors,
          term g (((q : ℕ)/g)/χ.conductor) χ.conductor χ.primitiveCharacter := by
    unfold source
    simp only [sum_sigma, T, indexSector]
  have htarget : (∑ x ∈ target N, T x) =
      ∑ g ∈ Icc 1 N, ∑ h ∈ Icc 1 N, ∑ f ∈ Icc 1 (N/(g*h)),
        ∑ᶠ ξ ∈ {χ : DirichletCharacter ℂ f | χ.IsPrimitive}, term g h f ξ := by
    unfold target
    simp only [sum_sigma, T]
    apply sum_congr rfl
    intro g _
    apply sum_congr rfl
    intro h _
    apply sum_congr rfl
    intro f hf
    exact sum_primitiveFinset (by have := (mem_Icc.mp hf).1; omega) (term g h f)
  rw [← hsource, ← htarget]
  calc
    _ = ∑ y ∈ (source block).image indexSector, T y := (sum_image (indexSector_injOn block)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr (indexSector_mapsTo hN))
      (fun y _ _ => hterm y.1 y.2.1 y.2.2.1 y.2.2.2)

/-- Move the divisors of the extra character level outside the conductor sum.
The resulting inner sequence is independent of the primitive conductor. -/
theorem sum_reindexed_sieve_terms (N : ℕ)
    (u : (Z f : ℕ) → DirichletCharacter ℂ f → ℝ) :
    (∑ g ∈ Icc 1 N, ∑ h ∈ Icc 1 N, ∑ f ∈ Icc 1 (N/(g*h)),
      ∑ᶠ ξ ∈ {χ : DirichletCharacter ℂ f | χ.IsPrimitive},
        (∑ d ∈ h.divisors, u ((N/g)/d) f ξ) / ((f : ℝ) * (h : ℝ)^2)) =
      groupedSieveEnergy (fun Z f =>
        ∑ᶠ ξ ∈ {χ : DirichletCharacter ℂ f | χ.IsPrimitive}, u Z f ξ) N := by
  unfold groupedSieveEnergy
  apply sum_congr rfl
  intro g _
  apply sum_congr rfl
  intro h _
  calc
    _ = ∑ f ∈ Icc 1 (N/(g*h)), ∑ d ∈ h.divisors,
        ((∑ᶠ ξ ∈ {χ : DirichletCharacter ℂ f | χ.IsPrimitive}, u ((N/g)/d) f ξ) / (f : ℝ)) /
          (h : ℝ)^2 := by
      apply sum_congr rfl
      intro f hf
      have hf₀ : f ≠ 0 := by have := (mem_Icc.mp hf).1; omega
      simp_rw [← sum_primitiveFinset hf₀]
      calc
        _ = ∑ ξ ∈ primitiveFinset f, ∑ d ∈ h.divisors,
            (u ((N/g)/d) f ξ / (f : ℝ)) / (h : ℝ)^2 := by
          apply sum_congr rfl
          intro ξ _
          rw [div_mul_eq_div_div, sum_div, sum_div]
        _ = ∑ d ∈ h.divisors, ∑ ξ ∈ primitiveFinset f,
            (u ((N/g)/d) f ξ / (f : ℝ)) / (h : ℝ)^2 := sum_comm
        _ = _ := by simp_rw [sum_div]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [sum_div]

end
end FareyAnchorSieve
