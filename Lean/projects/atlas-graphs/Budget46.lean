import Dilation46
open Dilation46
namespace Budget46
def Budget (g : ℕ → ℝ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |g n| ≤ C * Real.sqrt n

lemma shrink (m n : ℕ) (h : 100*m ≤ 81*n) :
    10 * Real.sqrt m ≤ 9 * Real.sqrt n := by
  have hc : 100*(m : ℝ) ≤ 81*n := by exact_mod_cast h
  have hm := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) m)
  have hn := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  nlinarith [Real.sqrt_nonneg (n:ℝ), Real.sqrt_nonneg (m:ℝ)]

lemma iterate (g : ℕ → ℝ) (C : ℝ) (hc : 0 ≤ C) (zero : g 0 = 0)
    (step : ∀ n : ℕ, 0 < n → ∃ m : ℕ, 100*m ≤ 81*n ∧
      |g n| ≤ C * Real.sqrt n + |g m|) :
    ∀ n : ℕ, |g n| ≤ 10*C*Real.sqrt n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 0
    · simp [h,zero]
    obtain ⟨m,hm,hs⟩ := step n (by omega)
    linarith [ih m (by omega),mul_le_mul_of_nonneg_left (shrink m n hm) hc]

theorem reverseBound (C : ℝ) (hc : 0 ≤ C) (h : ∀ n : ℕ, |T n| ≤ C * Real.sqrt n) :
    ∀ n : ℕ, |F n| ≤ 1200*C*Real.sqrt n := by
  have bh : ∀ n : ℕ, |H n| ≤ 10*C*Real.sqrt n := by
    apply iterate H C hc (by rw [right]; norm_num)
    intro n _
    refine ⟨13*n/19, by omega, ?_⟩
    have he : H n = T n - H (13*n/19) := by unfold T; rw [transfer]; ring
    rw [he]
    exact (abs_sub _ _).trans (add_le_add (h n) le_rfl)
  have bf := iterate F (120*C) (by positivity) (by simp [F])
  rw [show 1200*C = 10*(120*C) by ring]
  apply bf
  intro n _
  refine ⟨11*n/14, by omega, ?_⟩
  have hs : Real.sqrt ↑(143*n) ≤ 12 * Real.sqrt n := by
    push_cast
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 143*n by positivity),
      Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n),Real.sqrt_nonneg (n:ℝ)]
  rw [recover n]
  apply (abs_add_le _ _).trans
  exact add_le_add (by linarith [bh (143*n), mul_le_mul_of_nonneg_left hs hc]) le_rfl

theorem equivalence : Budget T ↔ Budget F := by
  constructor
  · rintro ⟨C,hc,h⟩
    exact ⟨1200*C, by positivity, reverseBound C hc h⟩
  · rintro ⟨C,hc,h⟩
    refine ⟨4*C, by positivity, ?_⟩
    intro n
    have b (m : ℕ) (hm : m ≤ n) : |F m| ≤ C*Real.sqrt n :=
      (h m).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hm)) hc)
    unfold T
    rw [left,right]
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_sub _ _) (abs_sub _ _)).trans
    linarith [b (n/209) (by omega), b (n/266) (by omega),
      b (n/143) (by omega), b (n/182) (by omega)]
#print axioms reverseBound
#print axioms equivalence
end Budget46
