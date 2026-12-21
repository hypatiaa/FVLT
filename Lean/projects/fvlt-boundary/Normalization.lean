import Mathlib

noncomputable section
namespace FVLT.Boundary

variable {I J K : Type} [Fintype I] [Fintype J]

def center (w f : I → ℝ) : ℝ := (∑ i, w i * f i) / ∑ i, w i

/-- Old frames and their features are fixed. The new frame is the none index. -/
theorem center_update (w f : I → ℝ) (s u : ℝ)
    (hw : 0 < ∑ i, w i) (hu : 0 ≤ u) :
    center (Option.elim · u w) (Option.elim · s f) - center w f =
      u / ((∑ i, w i) + u) * (s - center w f) := by
  simp only [center, Fintype.sum_option, Option.elim_none, Option.elim_some]
  have ha := add_pos_of_nonneg_of_pos hu hw
  have hb := add_pos_of_pos_of_nonneg hw hu
  field_simp
  ring

theorem zero_weight (w f : I → ℝ) (s : ℝ) (hw : 0 < ∑ i, w i) :
    center (Option.elim · 0 w) (Option.elim · s f) = center w f := by
  apply sub_eq_zero.mp
  rw [center_update w f s 0 hw le_rfl]
  simp

def distSq (z c : J → ℝ) : ℝ := ∑ j, (z j - c j)^2

def winner (book : K → J → ℝ) (z : J → ℝ) (c : K) : Prop :=
  ∀ d, d ≠ c → distSq z (book c) < distSq z (book d)

theorem shifted_gap (z c d : J → ℝ) (δ : ℝ) :
    distSq (fun j => z j - δ) d - distSq (fun j => z j - δ) c =
      distSq z d - distSq z c + 2 * δ * ∑ j, (d j - c j) := by
  unfold distSq
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem winner_shift_iff (book : K → J → ℝ) (z : J → ℝ) (c : K) (δ : ℝ) :
    winner book (fun j => z j - δ) c ↔
      ∀ d, d ≠ c → 0 < distSq z (book d) - distSq z (book c) +
        2 * δ * ∑ j, (book d j - book c j) := by
  unfold winner
  simp_rw [← shifted_gap, sub_pos]

theorem frame_certificate (w f : I → ℝ) (s u : ℝ)
    (hw : 0 < ∑ i, w i) (hu : 0 ≤ u)
    (book : K → J → ℝ) (x : J → ℝ) (c : K) :
    winner book (fun j => x j - center (Option.elim · u w) (Option.elim · s f)) c ↔
    ∀ d, d ≠ c →
      0 < distSq (fun j => x j - center w f) (book d) -
          distSq (fun j => x j - center w f) (book c) +
        2 * (u / ((∑ i, w i) + u) * (s - center w f)) *
          ∑ j, (book d j - book c j) := by
  rw [← winner_shift_iff, ← center_update w f s u hw hu]
  have aux (a b c : ℝ) : a - b - (c - b) = a - c := by ring
  simp only [aux]

/-- Score used by the learned product-code quantizer in exact arithmetic. -/
def score (z c : J → ℝ) := 2 * (∑ j, z j * c j) - ∑ j, c j ^ 2

theorem score_gap (z c d : J → ℝ) :
    score z c - score z d = distSq z d - distSq z c := by
  unfold score distSq
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem score_winner_iff (book : K → J → ℝ) (z : J → ℝ) (c : K) :
    (∀ d, d ≠ c → score z (book d) < score z (book c)) ↔ winner book z c := by
  unfold winner
  have h (d : K) : score z (book d) < score z (book c) ↔
      distSq z (book c) < distSq z (book d) := by
    rw [← sub_pos, score_gap, sub_pos]
  simp_rw [h]

#print axioms score_gap
#print axioms score_winner_iff
#print axioms center_update
#print axioms zero_weight
#print axioms shifted_gap
#print axioms winner_shift_iff
#print axioms frame_certificate
end FVLT.Boundary

