import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset ArithmeticFunction
open scoped Classical

namespace D57Lifts

noncomputable section

/-! ## 1. Exact `p - 1` vs `1` Lift Counting Under Wheel Insertion `W → p * W` -/

/-- The `p` lifts of residue `r` modulo `W` into `[0, p * W)`. -/
def lifts (W p r : ℕ) : Finset ℕ :=
  (range p).image (fun k => r + k * W)

/-- Every residue `r` has exactly `p` distinct lifts when `0 < W`. -/
theorem lift_count_eq_p {W p r : ℕ} (hW : 0 < W) : (lifts W p r).card = p := by
  unfold lifts
  rw [card_image_of_injective _ (fun a b hab => by
    have h1 : a * W = b * W := by omega
    exact Nat.eq_of_mul_eq_mul_right hW h1), card_range]

/-- When `p` is prime and `p ∤ W`, among the `p` lifts `r + k * W` (`k < p`),
there is a unique lift divisible by `p`. -/
theorem lift_div_p_card_eq_one {W p r : ℕ} (hp : p.Prime) (hcop : p.Coprime W) :
    ((lifts W p r).filter (fun x => p ∣ x)).card = 1 := by
  -- Existence: since `p.Coprime W`, `W` is invertible mod `p` (Bezout / `ZMod`), or by pigeonhole
  -- on `k ↦ (r + k * W) % p` which is injective on `range p`!
  have hinj_mod : Set.InjOn (fun k => (r + k * W) % p) (range p : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < p := mem_range.mp ha
    have hb' : b < p := mem_range.mp hb
    have hmod : (r + a * W) ≡ (r + b * W) [MOD p] := hab
    have hsub : a * W ≡ b * W [MOD p] := Nat.ModEq.add_left_cancel' r hmod
    have hab_mod : a ≡ b [MOD p] := Nat.ModEq.cancel_right_of_coprime hcop hsub
    exact (Nat.mod_eq_of_lt ha').symm.trans ((show a % p = b % p from hab_mod).trans (Nat.mod_eq_of_lt hb'))
  have himg : (range p).image (fun k => (r + k * W) % p) = range p := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨k, _, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.mod_lt _ hp.pos)
    · rw [card_image_of_injOn hinj_mod]
  have h0_mem : 0 ∈ (range p).image (fun k => (r + k * W) % p) := by
    rw [himg]; exact mem_range.mpr hp.pos
  obtain ⟨k₀, hk₀, hk₀_mod⟩ := mem_image.mp h0_mem
  have hfilter_eq : (lifts W p r).filter (fun x => p ∣ x) = {r + k₀ * W} := by
    ext x
    simp only [lifts, mem_filter, mem_image, mem_singleton]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, hdvd⟩
      have hkm : (r + k * W) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hkeq : k = k₀ := hinj_mod hk hk₀ (hkm.trans hk₀_mod.symm)
      rw [hkeq]
    · rintro rfl
      exact ⟨⟨k₀, hk₀, rfl⟩, Nat.dvd_of_mod_eq_zero hk₀_mod⟩
  rw [hfilter_eq, card_singleton]

/-- Exact `p - 1` vs `1` lift split for any residue `r` when `p` is prime and `p ∤ W`. -/
theorem lift_split_p_minus_one_vs_one {W p r : ℕ} (hW : 0 < W) (hp : p.Prime) (hcop : p.Coprime W) :
    ((lifts W p r).filter (fun x => ¬ p ∣ x)).card = p - 1 ∧
    ((lifts W p r).filter (fun x => p ∣ x)).card = 1 := by
  have h1 := lift_div_p_card_eq_one (r := r) hp hcop
  have htot := lift_count_eq_p (r := r) (p := p) hW
  have hadd := card_filter_add_card_filter_not (s := lifts W p r) (p := fun x => p ∣ x)
  exact ⟨by omega, h1⟩

/-- Exact totient conservation under prime wheel insertion `W → p * W` (`p ∤ W`):
`φ(p * W) = (p - 1) * φ(W)` and `φ(p * W) + φ(W) = p * φ(W)`. -/
theorem totient_lift_conservation {W p : ℕ} (hp : p.Prime) (hcop : p.Coprime W) :
    Nat.totient (p * W) = (p - 1) * Nat.totient W ∧
    Nat.totient (p * W) + Nat.totient W = p * Nat.totient W := by
  have hmul : Nat.totient (p * W) = Nat.totient p * Nat.totient W := Nat.totient_mul hcop
  rw [Nat.totient_prime hp] at hmul
  have hp1 : 1 ≤ p := hp.one_le
  refine ⟨hmul, ?_⟩
  rw [hmul, ← add_one_mul, Nat.sub_add_cancel hp1]

/-! ## 2. Full Roots of Unity Period Cancellation & Lift Conservation (Distinct from Primitive `μ`) -/

/-- For any `q ≥ 2` and any primitive `q`-th root of unity `ζ ∈ ℂ`, the sum of ALL `q`-th roots
of unity vanishes identically: `∑_{a=0}^{q-1} ζ^a = 0`. -/
theorem full_roots_sum_zero {q : ℕ} (hq : 2 ≤ q) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q) :
    ∑ a ∈ range q, ζ ^ a = 0 := by
  exact hζ.geom_sum_eq_zero (by omega)

/-- Exact full-root conservation across the `p - 1` vs `1` lift split:
splitting `∑_{a < pW} ζ^a = 0` into `p ∤ a` and `p ∣ a` (`a = p * b`, `b < W`). -/
theorem full_roots_lift_conservation {W p : ℕ} (hW : 1 ≤ W) (hp : 2 ≤ p) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (p * W)) :
    (∑ a ∈ (range (p * W)).filter (fun a => ¬ p ∣ a), ζ ^ a) +
    (∑ b ∈ range W, (ζ ^ p) ^ b) = 0 := by
  have hq : 2 ≤ p * W := by nlinarith
  have hzero := full_roots_sum_zero hq hζ
  have hpart : ∑ a ∈ range (p * W), ζ ^ a =
      (∑ a ∈ (range (p * W)).filter (fun a => ¬ p ∣ a), ζ ^ a) +
      (∑ a ∈ (range (p * W)).filter (fun a => p ∣ a), ζ ^ a) := by
    rw [add_comm]
    exact (sum_filter_add_sum_filter_not (range (p * W)) (fun a => p ∣ a) (fun a => ζ ^ a)).symm
  have hdiv_set : (range (p * W)).filter (fun a => p ∣ a) = (range W).image (fun b => p * b) := by
    ext a
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hlt, ⟨b, rfl⟩⟩
      have hb : b < W := by
        by_contra hge
        push Not at hge
        have := Nat.mul_le_mul_left p hge
        omega
      exact ⟨b, hb, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left hb (by omega), ⟨b, rfl⟩⟩
  have hdiv_sum : ∑ a ∈ (range (p * W)).filter (fun a => p ∣ a), ζ ^ a =
      ∑ b ∈ range W, (ζ ^ p) ^ b := by
    rw [hdiv_set, sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) h)]
    refine sum_congr rfl (fun b _ => ?_)
    rw [pow_mul]
  rw [hdiv_sum] at hpart
  rw [← hpart, hzero]

/-! ## 3. Non-Periodicity of `μ(n)` (No Zero-Per-Wheel-Block Claim for `μ`) -/

/-- The Möbius function `μ(n)` is not periodic for ANY positive period `T > 0`:
for every `T > 0`, `1 + (T + 2) * T = (T + 1)²` has `μ = 0 ≠ 1 = μ(1)`. -/
theorem moebius_not_periodic (T : ℕ) (hT : 0 < T) :
    ¬ (∀ n : ℕ, moebius (n + T) = moebius n) := by
  intro hper
  have hmul : ∀ k : ℕ, moebius (1 + k * T) = moebius 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have heq : 1 + (k + 1) * T = (1 + k * T) + T := by ring
      rw [heq, hper, ih]
  have hsq_eq : 1 + (T + 2) * T = (T + 1) * (T + 1) := by ring
  have h1 := hmul (T + 2)
  rw [hsq_eq, moebius_apply_one] at h1
  have hnsq : ¬ Squarefree ((T + 1) * (T + 1)) := by
    intro hs
    have hu := hs (T + 1) dvd_rfl
    have := Nat.isUnit_iff.mp hu
    omega
  rw [moebius_eq_zero_of_not_squarefree hnsq] at h1
  omega

end

end D57Lifts
