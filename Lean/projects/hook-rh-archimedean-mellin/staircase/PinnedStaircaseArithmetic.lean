import PinnedHighestPolyPort

/-!
The natural and integer arithmetic of the pinned negative column count.
The definitions and theorem are adapted from the files and commits recorded in
UPSTREAM_PROVENANCE.md, replacing the number-field data by its numerical fields.
-/

open scoped BigOperators

namespace HookRH.PinnedStaircaseArithmetic

structure Data where
  r : ℕ
  m : ℕ
  t : ℕ
  k : ℕ
  halfGap : ℕ
  k_pos : 0 < k
  hundred_mul_m_le_k : 100 * m ≤ k
  k_le_r : k ≤ r
  k_add_t_add_one_le_halfGap : k + t + 1 ≤ halfGap
  k_eq : k = r + 1 - m
  k_even : Even k

namespace Data

def gap (S : Data) : ℕ := 2 * S.halfGap

def shiftedWeight (S : Data) (i weight : ℕ) : ℕ := weight + (i + 1) * S.halfGap

def liftWeight (S : Data) (j weight : ℕ) : ℕ := S.shiftedWeight (2 * j) weight

def targetParameter (S : Data) (weight i : ℕ) : ℤ :=
  if i + 1 < S.k then S.k / 2 - 1 - i else -S.shiftedWeight (2 * (i + 1 - S.k) + 1) weight

def colsMinus (S : Data) (j weight h : ℕ) : ℕ :=
  (S.targetParameter weight (S.r - h - 1) ⊓ (-S.liftWeight j weight - S.t / 2) -
    S.targetParameter weight (S.r - h) - 1).toNat

theorem targetParameter_eq (S : Data) (weight i : ℕ) :
    S.targetParameter weight i =
      if i + 1 < S.k then (S.k / 2 - 1 - i : ℤ)
      else S.halfGap - S.liftWeight (i + 2 - S.k) weight := by
  rw [targetParameter]
  split_ifs with hi
  · rfl
  · rw [liftWeight, shiftedWeight, shiftedWeight, show i + 2 - S.k = i + 1 - S.k + 1 by omega]
    push_cast
    ring

theorem liftWeight_eq (S : Data) (j weight : ℕ) :
    S.liftWeight j weight = weight + j * S.gap + S.halfGap := by
  simp only [liftWeight, shiftedWeight, gap]
  ring

theorem colsMinus_eq (S : Data) (j : ℕ) (hj : j ≤ S.m) (weight h : ℕ) :
    S.colsMinus j weight h =
      ActualStaircase.multiplicity (S.m - j) (S.halfGap - S.t / 2 - 1) (S.gap - 1) h := by
  have hk := S.k_pos
  have hkm := S.hundred_mul_m_le_k
  have hkr := S.k_le_r
  have hH := S.k_add_t_add_one_le_halfGap
  have hkdef := S.k_eq
  have hgap : S.gap = 2 * S.halfGap := rfl
  have hkev := S.k_even
  simp only [ActualStaircase.multiplicity, colsMinus, targetParameter_eq, liftWeight_eq]
  have hJ : (0 : ℤ) ≤ (j : ℤ) * S.gap := by positivity
  rcases lt_or_ge h S.m with hlt | hge
  · have e1 : S.r - h - 1 + 2 - S.k = S.m - h := by omega
    have e2 : S.r - h + 2 - S.k = S.m - h + 1 := by omega
    rw [ite_eq_right (show ¬ (S.r - h - 1 + 1 < S.k) by omega),
      ite_eq_right (show ¬ (S.r - h + 1 < S.k) by omega), e1, e2]
    push_cast
    simp only [add_mul, one_mul]
    clear e1 e2
    rcases lt_trichotomy j (S.m - h) with hu | hu | hu
    · rw [ite_eq_right (show ¬ h = S.m - j by omega), ite_eq_left (show h < S.m - j by omega)]
      have hU : ((S.m - h : ℕ) : ℤ) * S.gap ≥ (j : ℤ) * S.gap + S.gap := by
        have : ((j : ℤ) + 1) ≤ ((S.m - h : ℕ) : ℤ) := by omega
        nlinarith
      generalize ((S.m - h : ℕ) : ℤ) * S.gap = U at *
      generalize (j : ℤ) * S.gap = J at *
      omega
    · rw [ite_eq_left (show h = S.m - j by omega), ← hu]
      generalize (j : ℤ) * S.gap = J at *
      omega
    · rw [ite_eq_right (show ¬ h = S.m - j by omega), ite_eq_right (show ¬ h < S.m - j by omega)]
      have hU : ((S.m - h : ℕ) : ℤ) * S.gap + S.gap ≤ (j : ℤ) * S.gap := by
        have : ((S.m - h : ℕ) : ℤ) + 1 ≤ (j : ℤ) := by omega
        nlinarith
      generalize ((S.m - h : ℕ) : ℤ) * S.gap = U at *
      generalize (j : ℤ) * S.gap = J at *
      omega
  · rcases eq_or_lt_of_le hge with heq | hgt
    · subst heq
      have e2 : S.r - S.m + 2 - S.k = 1 := by omega
      rw [ite_eq_left (show S.r - S.m - 1 + 1 < S.k by omega),
        ite_eq_right (show ¬ (S.r - S.m + 1 < S.k) by omega), e2]
      push_cast
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [ite_eq_left (show S.m = S.m - 0 by omega)]
        omega
      · rw [ite_eq_right (show ¬ S.m = S.m - j by omega), ite_eq_right (show ¬ S.m < S.m - j by omega)]
        have : (S.gap : ℤ) ≤ (j : ℤ) * S.gap := by nlinarith
        generalize (j : ℤ) * S.gap = J at *
        omega
    · rw [ite_eq_right (show ¬ h = S.m - j by omega), ite_eq_right (show ¬ h < S.m - j by omega),
        ite_eq_left (show S.r - h - 1 + 1 < S.k by omega), ite_eq_left (show S.r - h + 1 < S.k by omega)]
      generalize (j : ℤ) * S.gap = J at *
      omega

def ambientRank (S : Data) : ℕ := S.r + (S.t - 9 * S.m - 1 - S.r)

theorem activeRank_lt_ambient (S : Data) (j : ℕ) : S.m - j < S.ambientRank := by
  have hk := S.hundred_mul_m_le_k
  have hp := S.k_pos
  have hr := S.k_le_r
  unfold ambientRank
  omega

theorem highestPoly_eval_staircase_square {Φ K : Type} [Fintype Φ] [CommRing K]
    (S : Data) (weight : Φ → ℕ) (j : ℕ) (hj : j ≤ S.m)
    (n : ℕ) (hn : n + 1 = S.m - j)
    (A : Φ → Matrix (Fin S.ambientRank) (Fin S.ambientRank) K) :
    PinnedHighestPolyPort.evaluate (fun _ : Φ => S.ambientRank)
        (fun v => ActualStaircase.squareAssignment (A v))
        (PinnedHighestPolyPort.highestPoly ℤ (fun v => S.colsMinus j (weight v))
          (fun _ : Φ => S.ambientRank)) =
      ∏ v, Archimedean.staircasePoly
        (Archimedean.leadingBlock (A v) ((hn.trans_lt (S.activeRank_lt_ambient j)).le))
        (S.halfGap - S.t / 2 - 1) (S.gap - 1) := by
  refine PinnedHighestPolyPort.highestPoly_eval_staircase_square _ _ n _ _
    (fun _ => hn.trans_lt (S.activeRank_lt_ambient j)) ?_ A
  intro v h
  rw [hn, S.colsMinus_eq j hj]

end Data

end HookRH.PinnedStaircaseArithmetic
