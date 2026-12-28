import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
open scoped Classical

namespace D61Combined

/-! ## Part 1: Exact Opposite-Sign Deletion Floor on `WindCap` `pooled` and `separated` Charge -/

def pktSum (A : Finset ℕ) (w : ℕ → ℤ) : ℤ := ∑ e ∈ A, w e
def pktCross (A : Finset ℕ) (w : ℕ → ℤ) : ℤ := (pktSum A w) ^ 2 - (A.card : ℤ)

/-- Deleting any opposite-sign pair `{a, b}` (`a ≠ b`, `w a + w b = 0`) from a packet `A`
leaves `pktSum` invariant, reduces `card` by `2`, and strictly increases `pktCross` by `+2`. -/
theorem cross_after_opp_deletion {A : Finset ℕ} {w : ℕ → ℤ} {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) (hopp : w a + w b = 0) :
    let A' := (A.erase a).erase b
    pktSum A' w = pktSum A w ∧
    (A'.card : ℤ) + 2 = (A.card : ℤ) ∧
    pktCross A' w = pktCross A w + 2 := by
  intro A'
  have hb' : b ∈ A.erase a := mem_erase.mpr ⟨hne.symm, hb⟩
  have hsum : pktSum A' w = pktSum A w := by
    unfold pktSum
    have h1 := add_sum_erase A w ha
    have h2 := add_sum_erase (A.erase a) w hb'
    linarith
  have hcard : (A'.card : ℤ) + 2 = (A.card : ℤ) := by
    have c1 : (A.erase a).card + 1 = A.card := card_erase_add_one ha
    have c2 : A'.card + 1 = (A.erase a).card := card_erase_add_one hb'
    omega
  refine ⟨hsum, hcard, ?_⟩
  unfold pktCross
  rw [hsum]
  omega

/-- Monotone non-decreasing floor: deleting any opposite-sign pair NEVER decreases `pooled` charge
`n * max(cross, 0)` (for any clock weight `n ≥ 0`). -/
theorem pooled_nondecreasing_under_opp_deletion {A : Finset ℕ} {w : ℕ → ℤ} {a b : ℕ} {n : ℤ}
    (hn : 0 ≤ n) (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) (hopp : w a + w b = 0) :
    n * max (pktCross A w) 0 ≤ n * max (pktCross ((A.erase a).erase b) w) 0 := by
  have hcr := (cross_after_opp_deletion ha hb hne hopp).2.2
  have hmax : max (pktCross A w) 0 ≤ max (pktCross ((A.erase a).erase b) w) 0 := by
    rw [hcr]
    exact max_le_max_right 0 (by omega)
  exact mul_le_mul_of_nonneg_left hmax hn

/-- Unconditional lower bound on `separated` after any opposite-sign deletion:
for ANY split `shared' + other' = cross(A')`, `separated(A') ≥ pooled(A') ≥ pooled(A)`. -/
theorem separated_ge_pooled_after_opp_deletion {A : Finset ℕ} {w : ℕ → ℤ} {a b : ℕ}
    {n shared' other' : ℤ}
    (hn : 0 ≤ n) (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) (hopp : w a + w b = 0)
    (hsplit : shared' + other' = pktCross ((A.erase a).erase b) w) :
    n * max (pktCross A w) 0 ≤ n * (max shared' 0 + max other' 0) := by
  have h1 := pooled_nondecreasing_under_opp_deletion hn ha hb hne hopp
  have h2 : max (pktCross ((A.erase a).erase b) w) 0 ≤ max shared' 0 + max other' 0 := by
    rw [← hsplit]
    exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hn)

/-! ## Part 2: Wilson Zero-Frequency Exceptional Term (`h = 0` Recovers `S_p(0)` With Zero Saving) -/

private lemma mul_sub_one_geom_sum (z : ℂ) (p : ℕ) :
    (z - 1) * ∑ k ∈ range p, z ^ k = z ^ p - 1 := by
  induction p with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- Exact discrete Fourier inversion at `r = 0`: for any `p`, primitive `p`-th root `ζ ∈ ℂ`,
and weights `w : ℕ → ℂ` with `w 0 = 0`, summing the DFT `w_hat(k) = ∑_{r < p} w r * ζ^(k * r)`
over all `k < p` vanishes identically: `∑_{k < p} w_hat(k) = 0`. -/
theorem dft_sum_eq_zero_of_w0_zero {p : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (w : ℕ → ℂ) (hw0 : w 0 = 0) :
    ∑ k ∈ range p, ∑ r ∈ range p, w r * ζ ^ (k * r) = 0 := by
  rw [sum_comm]
  refine sum_eq_zero (fun r hr => ?_)
  rw [← mul_sum]
  by_cases hr0 : r = 0
  · subst hr0; simp [hw0]
  · have hr_lt : r < p := mem_range.mp hr
    have hpow_ne : ζ ^ r ≠ 1 := by
      intro h1
      have hdvd := hζ.dvd_of_pow_eq_one r h1
      have hpos : 0 < r := by omega
      have hle := Nat.le_of_dvd hpos hdvd
      omega
    have hgeom : ∑ k ∈ range p, ζ ^ (k * r) = 0 := by
      have hrewrite : ∀ k, ζ ^ (k * r) = (ζ ^ r) ^ k := fun k => by
        rw [mul_comm, pow_mul]
      simp_rw [hrewrite]
      have hmul := mul_sub_one_geom_sum (ζ ^ r) p
      have hzp : (ζ ^ r) ^ p = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      rw [hzp, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hpow_ne)
    rw [hgeom, mul_zero]

/-- Exact Ramanujan-sum completion identity at `h = 0`:
for any `p ≥ 2`, primitive `p`-th root `ζ`, and weights `w` with `w 0 = 0`,
`((p - 1) * w_hat(0) - ∑_{k=1}^{p-1} w_hat(k)) = p * w_hat(0)`.
Thus the Wilson `a = -u⁻¹ mod p` Kloosterman completion at the original zero frequency `h = 0`
reduces identically to `w_hat(0) = ∑ w(r)` with zero saving. -/
theorem wilson_zero_freq_exceptional_identity {p : ℕ} (hp : 2 ≤ p) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (w : ℕ → ℂ) (hw0 : w 0 = 0) :
    let what : ℕ → ℂ := fun k => ∑ r ∈ range p, w r * ζ ^ (k * r)
    ((p - 1 : ℂ) * what 0 - ∑ k ∈ Ico 1 p, what k) = (p : ℂ) * what 0 := by
  intro what
  have hsum0 : ∑ k ∈ range p, what k = 0 := dft_sum_eq_zero_of_w0_zero hζ w hw0
  have hsplit : range p = insert 0 (Ico 1 p) := by
    ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
  have hnot : (0 : ℕ) ∉ Ico 1 p := by simp [mem_Ico]
  rw [hsplit, sum_insert hnot] at hsum0
  have hIco : ∑ k ∈ Ico 1 p, what k = -what 0 := eq_neg_of_add_eq_zero_right hsum0
  rw [hIco]
  ring

end D61Combined
