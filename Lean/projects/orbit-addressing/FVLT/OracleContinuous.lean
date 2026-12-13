import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Exact complex phases for the viewer. Time u = s/(2Q), beta in turns.
A nonzero signed displacement gives the same unordered pair as its magnitude. -/
namespace FVLT.Address
open Complex

noncomputable def turn (x : ℝ) := Complex.exp (x * (2 * Real.pi * I))

def crossing (p t b u : ℝ) : Prop := turn (p*u-b) = turn ((p-t)*u)

theorem crossing_iff (p t b u : ℝ) :
    crossing p t b u ↔ ∃ m : ℤ, t*u = b + m := by
  have hn : (2 * Real.pi * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  rw [crossing, turn, turn, exp_eq_exp_iff_exists_int]
  apply exists_congr
  intro m
  rw [← add_mul, mul_left_inj' hn]
  have eq : p*u-b = (p-t)*u + (m : ℝ) ↔ t*u = b + m := by
    constructor <;> intro h <;> linarith
  exact_mod_cast eq

theorem forward_hit (p b : ℝ) {t D : ℝ} (hd : 0 < D) (ht : D ≤ t) :
    ∃ u : ℝ, 0 ≤ u ∧ u < 1/D ∧ crossing p t b u := by
  have h := hd.trans_le ht
  refine ⟨Int.fract b / t, div_nonneg (Int.fract_nonneg _) h.le, ?_, ?_⟩
  · exact (div_lt_div_of_pos_right (Int.fract_lt_one _) h).trans_le
      (one_div_le_one_div_of_le hd ht)
  · apply (crossing_iff _ _ _ _).mpr
    refine ⟨-⌊b⌋, ?_⟩
    rw [mul_div_cancel₀ _ h.ne', Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]

theorem reverse_hit (p b : ℝ) {t D : ℝ} (hd : 0 < D) (ht : D ≤ t) :
    ∃ u : ℝ, 0 ≤ u ∧ u < 1/D ∧ crossing p (-t) b u := by
  obtain ⟨u,h0,h1,hc⟩ := forward_hit p (-b) hd ht
  obtain ⟨m,hm⟩ := (crossing_iff _ _ _ _).mp hc
  refine ⟨u,h0,h1,(crossing_iff _ _ _ _).mpr ⟨-m,?_⟩⟩
  rw [Int.cast_neg,neg_mul,hm]
  ring

theorem both_continuous (p b : ℝ) {t D : ℝ} (hd : 0 < D) (ht : D ≤ t) :
    (∃ u : ℝ, 0 ≤ u ∧ u < 1/D ∧ crossing p t b u ∧ crossing p (-t) b u) ↔
      ∃ z : ℤ, 2*b = z := by
  constructor
  · rintro ⟨u,_,_,h1,h2⟩
    obtain ⟨m,hm⟩ := (crossing_iff _ _ _ _).mp h1
    obtain ⟨n,hn⟩ := (crossing_iff _ _ _ _).mp h2
    refine ⟨-(m+n),?_⟩
    push_cast
    linarith
  · rintro ⟨z,hz⟩
    obtain ⟨u,h0,h1,hc⟩ := forward_hit p b hd ht
    obtain ⟨m,hm⟩ := (crossing_iff _ _ _ _).mp hc
    refine ⟨u,h0,h1,hc,(crossing_iff _ _ _ _).mpr ⟨-z-m,?_⟩⟩
    push_cast
    linarith

theorem slider_opposites (p : ℝ) {t D : ℝ} (hd : 0 < D) (ht : D ≤ t)
    (j : ℕ) (hj : j < 240) :
    (∃ u : ℝ, 0 ≤ u ∧ u < 1/D ∧ crossing p t (j/240) u ∧ crossing p (-t) (j/240) u)
      ↔ j = 0 ∨ j = 120 := by
  rw [both_continuous p _ hd ht]
  constructor
  · rintro ⟨z,hz⟩
    have e : (j : ℝ) = 120 * z := by linarith
    have e' : (j : ℤ) = 120 * z := by exact_mod_cast e
    omega
  · rintro (rfl | rfl)
    · exact ⟨0,by norm_num⟩
    · exact ⟨1,by norm_num⟩

theorem stationary_relative (p b u : ℝ) :
    crossing p 0 b u ↔ ∃ z : ℤ, b = z := by
  rw [crossing_iff]
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨-m,by rw [Int.cast_neg]; linarith⟩
  · rintro ⟨m,hm⟩
    exact ⟨-m,by rw [Int.cast_neg]; linarith⟩

end FVLT.Address
