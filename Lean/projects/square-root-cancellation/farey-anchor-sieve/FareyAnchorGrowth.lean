import FareyAnchorJoin
import FareyAnchorConstants
import FareyResidueGrowth
import PrincipalMertensAdapter
import PrimitiveSievePrefix

/-! The all-denominator large-sieve transfer from the actual Mertens coefficients. -/

namespace FareyAnchorSieve

open Finset
open scoped Classical
noncomputable section

/-- FAR-25 uses the sum over anchors with weight `1/q`, at the original order `N`. -/
def weightedAnchorEnergy (N : ℕ) (block : Finset ℕ+) : ℝ :=
  ∑ q ∈ block, (((q : ℕ) : ℝ)⁻¹) *
    ∑ a : (ZMod (q : ℕ))ˣ, ‖FareyComposite.rankError N a‖ ^ 2

theorem weightedAnchorEnergy_of_Mertens
    (hM : Ratioque.CrystalBridge.MertensCancellation) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (block : Finset ℕ+),
      0 < N → (∀ q ∈ block, (q : ℕ) ≤ N) →
      weightedAnchorEnergy N block ≤ C * (N : ℝ)^(2 + ε) := by
  let δ : ℝ := ε / 9
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨D, hD, hτ⟩ := exists_divisorPowerBound δ hδ
  obtain ⟨D₀, hD₀, hτ₀⟩ := exists_divisorPowerBound (1/2 : ℝ) (by norm_num)
  obtain ⟨H, hH, hpoint⟩ := FareyComposite.mertens_nat_bound_of_crystal hM (δ/2) (by positivity)
  let C := H^2 * ∑' m : ℕ, 1 / (m : ℝ)^(1+δ)
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => by positivity)
  have hE (Z : ℕ) : coeffEnergy FareyComposite.mertens Z ≤ C * (Z : ℝ)^(1+δ) := by
    apply coeffEnergy_le hδ hH _ Z
    intro n hn
    rw [show (1 + δ) / 2 = 1 / 2 + δ / 2 by ring]
    exact hpoint n hn
  let K := ((2 + 2 * Real.pi) * C) * (D₀ * (∑' g : ℕ, 1 / (g : ℝ)^2) *
    (∑' h : ℕ, 1 / (h : ℝ)^(3/2 : ℝ)))
  have hK : 0 ≤ K := by
    have hsum₂ : 0 ≤ ∑' g : ℕ, 1 / (g : ℝ)^2 := tsum_nonneg fun _ => by positivity
    have hsum₃ : 0 ≤ ∑' h : ℕ, 1 / (h : ℝ)^(3/2 : ℝ) := tsum_nonneg fun _ => by positivity
    dsimp [K]
    positivity
  let L₀ := logLoss δ
  have hL₀ : 0 ≤ L₀ := logLoss_nonneg hδ
  refine ⟨9 * D^6 * L₀^2 * K, by positivity, fun N block hN hblock => ?_⟩
  let B := D * (N : ℝ)^δ
  let W := L₀ * (N : ℝ)^δ
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hBW : 0 ≤ 9 * B^4 * W^2 := by positivity
  have hcard (n : ℕ) (hn : 0 < n) (hnN : n ≤ N) : (n.divisors.card : ℝ) ≤ B :=
    divisorCard_le_at_scale hD hδ.le hτ hn hnN
  have hweight (f h : ℕ) [NeZero f] [NeZero (f*h)] (hf : 1 < f) (hh : 0 < h)
      (hfh : f*h ≤ N) (ξ : DirichletCharacter ℂ f) (hξ : ξ.IsPrimitive) :
      ‖FareyComposite.characterWeight (ξ.changeLevel (dvd_mul_right f h))‖ ^ 2 ≤
        (9 * B^4 * W^2) / ((f : ℝ) * (h : ℝ)^2) := by
    have hf₀ := Nat.zero_lt_of_lt hf
    have hhN := (Nat.le_mul_of_pos_left h hf₀).trans hfh
    have hfN := (Nat.le_mul_of_pos_right f hh).trans hfh
    exact norm_lift_weight_sq_le hf hh ξ hξ hB hW (hcard h hh hhN)
      (hcard (f*h) (Nat.mul_pos hf₀ hh) hfh) (one_add_log_le_at_scale hδ hf₀ hfN)
  have hs (Z Q : ℕ) := primitiveEnergy_prefix_le (fun m => (FareyComposite.mertens (Z/m) : ℂ)) Z Q
  have hgroup := grouped_sieve_le hδ.le (show 0 ≤ 2 * Real.pi by positivity) hC hD₀ hτ₀
    (coeffEnergy FareyComposite.mertens) (coeffEnergy_nonneg _) hE
    (fun Z f => primitiveEnergy (fun m => (FareyComposite.mertens (Z/m) : ℂ)) Z f) hs N
  change groupedSieveEnergy (fun Z f => ∑ᶠ ξ ∈ {χ : DirichletCharacter ℂ f | χ.IsPrimitive},
    mertensTwistTerm Z f ξ) N ≤ K * ((N : ℝ)^2 * (N : ℝ)^δ) at hgroup
  calc
    _ ≤ (B^2 * (9 * B^4 * W^2)) * _ :=
      block_le_grouped_sieve N block hblock hB hBW hcard hweight
    _ ≤ (B^2 * (9 * B^4 * W^2)) * (K * ((N : ℝ)^2 * (N : ℝ)^δ)) :=
      mul_le_mul_of_nonneg_left hgroup (by positivity)
    _ = _ := close_anchor_exponent (ε := ε) hN

end
end FareyAnchorSieve
