import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option linter.unusedVariables false

open Finset
open scoped Classical

namespace D61Audit

/-- Algebraic packet model. Application to WindCap uses w = μ, so w e ^ 2 = 1 on support. -/
def pktSum (A : Finset ℕ) (w : ℕ → ℤ) : ℤ := ∑ e ∈ A, w e
def pktCross (A : Finset ℕ) (w : ℕ → ℤ) : ℤ := (pktSum A w) ^ 2 - (A.card : ℤ)

theorem cross_after_opp_deletion {A : Finset ℕ} {w : ℕ → ℤ} {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) (hopp : w a + w b = 0) :
    pktSum ((A.erase a).erase b) w = pktSum A w ∧
    (((A.erase a).erase b).card : ℤ) + 2 = (A.card : ℤ) ∧
    pktCross ((A.erase a).erase b) w = pktCross A w + 2 := by
  have hb' : b ∈ A.erase a := mem_erase.mpr ⟨hne.symm, hb⟩
  have hsum : pktSum ((A.erase a).erase b) w = pktSum A w := by
    unfold pktSum
    have h1 := add_sum_erase A w ha
    have h2 := add_sum_erase (A.erase a) w hb'
    linarith
  have hcard_nat : ((A.erase a).erase b).card + 2 = A.card := by
    rw [card_erase_of_mem hb', card_erase_of_mem ha]
    have h2card : 1 < A.card := Finset.one_lt_card.mpr ⟨a, ha, b, hb, hne⟩
    omega
  have hcard : (((A.erase a).erase b).card : ℤ) + 2 = (A.card : ℤ) := by
    exact_mod_cast hcard_nat
  refine ⟨hsum, hcard, ?_⟩
  unfold pktCross
  rw [hsum]
  omega

theorem pooled_nondecreasing_under_opp_deletion {A : Finset ℕ} {w : ℕ → ℤ} {a b : ℕ} {n : ℤ}
    (hn : 0 ≤ n) (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) (hopp : w a + w b = 0) :
    n * max (pktCross A w) 0 ≤ n * max (pktCross ((A.erase a).erase b) w) 0 := by
  have hcr := (cross_after_opp_deletion ha hb hne hopp).2.2
  have hmax : max (pktCross A w) 0 ≤ max (pktCross ((A.erase a).erase b) w) 0 := by
    rw [hcr]
    exact max_le_max_right 0 (by omega)
  exact mul_le_mul_of_nonneg_left hmax hn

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

theorem dft_sum_eq_zero_of_w0_zero {p : ℕ} (hp : 2 ≤ p) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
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
      have hrewrite : ∀ k, ζ ^ (k * r) = (ζ ^ r) ^ k := fun k => by rw [mul_comm, pow_mul]
      simp_rw [hrewrite]
      rw [geom_sum_eq hpow_ne, ← pow_mul, mul_comm r p, pow_mul, hζ.pow_eq_one, one_pow,
          sub_self, zero_div]
    rw [hgeom, mul_zero]

theorem wilson_zero_freq_exceptional_identity {p : ℕ} (hp : 2 ≤ p) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (w : ℕ → ℂ) (hw0 : w 0 = 0) :
    let what : ℕ → ℂ := fun k => ∑ r ∈ range p, w r * ζ ^ (k * r)
    ((p - 1 : ℂ) * what 0 - ∑ k ∈ Ico 1 p, what k) = (p : ℂ) * what 0 := by
  intro what
  have hsum0 : ∑ k ∈ range p, what k = 0 := dft_sum_eq_zero_of_w0_zero hp hζ w hw0
  have hsplit : range p = insert 0 (Ico 1 p) := by
    ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
  have hnot : (0 : ℕ) ∉ Ico 1 p := by simp [mem_Ico]
  rw [hsplit, sum_insert hnot] at hsum0
  have hIco : ∑ k ∈ Ico 1 p, what k = -what 0 := eq_neg_of_add_eq_zero_right hsum0
  rw [hIco]
  ring

end D61Audit

#print axioms D61Audit.cross_after_opp_deletion
#print axioms D61Audit.pooled_nondecreasing_under_opp_deletion
#print axioms D61Audit.separated_ge_pooled_after_opp_deletion
#print axioms D61Audit.dft_sum_eq_zero_of_w0_zero
#print axioms D61Audit.wilson_zero_freq_exceptional_identity
