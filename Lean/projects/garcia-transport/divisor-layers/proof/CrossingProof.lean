import DivisorStep
import ExactValues
namespace AtlasPairs.SupercharUnconditional.FixedHeight
open Finset
theorem crossed : 0 < total 64462 ∧ total 64463 < 0 :=
  ⟨positive_of_certificate (replaySound scale) eval64462,
   negative_of_certificate (replaySound scale) eval64463⟩

theorem eventual_gap :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      bandSum N ^ 2 + c*(N : ℝ) ≤ ∑ z ∈ highPairs N 64463, pairWeight z :=
  eventual_64463 (replaySound scale) eval64463

theorem layers :
    layer scale 64462 1 = ⟨3176825655099,3176825784184⟩ ∧
    layer scale 64462 7 = ⟨-501999101235,-501999098592⟩ ∧
    layer scale 64463 7 = ⟨-502414134812,-502414132167⟩ ∧
    layer scale 64462 9209 = ⟨-61822217,-61822216⟩ ∧
    layer scale 64463 9209 = ⟨-74544777,-74544776⟩ ∧
    layer scale 64463 64463 = ⟨5937194,5937195⟩ := by native_decide

noncomputable def changeAt (e : ℕ) := layerReal 64463 e - layerReal 64462 e

theorem two_layers :
    0 < total 64462 + changeAt 1 ∧
    0 < total 64462 + changeAt 7 ∧
    total 64462 + changeAt 1 + changeAt 7 < 0 := by
  have h := eval_sound (S:=scale) (by norm_num [scale]) (replaySound scale) 64462 (by decide)
  have hn := layer_sound (S:=scale) (by norm_num [scale]) (replaySound scale)
  have a := hn 64462 1 (by simp)
  have b := hn 64463 1 (by simp)
  have c := hn 64462 7 (by simp)
  have d := hn 64463 7 (by simp)
  obtain ⟨ha,hc,hd,_⟩ := layers
  rw [eval64462] at h
  rw [ha] at a
  rw [first64463] at b
  rw [hc] at c
  rw [hd] at d
  unfold total changeAt
  norm_num [Holds,scale] at h a b c d
  constructor
  · linarith
  constructor <;> linarith

end AtlasPairs.SupercharUnconditional.FixedHeight
