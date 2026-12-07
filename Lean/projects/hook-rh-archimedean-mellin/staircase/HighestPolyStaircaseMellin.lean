import ConcreteStaircaseMellin
import AmbientMellin
import PinnedHighestPolyPort
import PinnedStaircaseArithmetic

/-! The ambient moment of the pinned highestPoly definition, evaluated on the
same leading block used by the measured positive QR factors. -/

open MeasureTheory
open HookRH.ActualStaircase
open RelativeFock.StaircaseQR

noncomputable section

namespace RelativeFock

def ambientHighestPoly {f : ℕ} (N : Fin f → ℕ) (κ : Fin f → ℕ → ℕ)
    (Z : AmbientSamples N) : ℂ :=
  HookRH.PinnedHighestPolyPort.evaluate N (fun v ↦ squareAssignment (Z v))
    (HookRH.PinnedHighestPolyPort.highestPoly ℤ κ N)

/-- Evaluating the pinned integer polynomial on the full matrices uses exactly
the leading staircase at each place, with no change to the minor powers. -/
theorem ambientHighestPoly_eq_leading {f : ℕ} (N : Fin f → ℕ) (κ : Fin f → ℕ → ℕ)
    (n B Δ : ℕ) (hq : ∀ v, n + 1 < N v)
    (hκ : ∀ v h, κ v h = multiplicity (n + 1) B (Δ - 1) h) (Z : AmbientSamples N) :
    ambientHighestPoly N κ Z = staircaseAtPlaces B Δ (leadingSamples (fun v ↦ (hq v).le) Z) :=
  HookRH.PinnedHighestPolyPort.highestPoly_eval_staircase_square N κ n B (Δ - 1) hq hκ Z

/-- The complete normalized anchored moment on the full independent Gaussian
matrices for the pinned highestPoly definition with its staircase counts. -/
theorem ambientHighestPoly_mellin {f : ℕ} (N : Fin f → ℕ) (κ : Fin f → ℕ → ℕ)
    (n B Δ : ℕ) (hΔ : 0 < Δ) (hq : ∀ v, n + 1 < N v)
    (hκ : ∀ v h, κ v h = multiplicity (n + 1) B (Δ - 1) h) :
    AmbientMellinBridge B Δ (ambientHighestPoly N κ)
      (logRadius ∘ leadingSamples (fun v ↦ (hq v).le)) := by
  exact ambientMellin_of_leading (fun v ↦ (hq v).le) B Δ (gaussianConfig f (n + 1))
    (staircaseAtPlaces B Δ) (ambientHighestPoly N κ) logRadius
    (leadingSamples_preserving (fun v ↦ (hq v).le))
    (staircaseAtPlaces_measurable B Δ) (ambientHighestPoly_eq_leading N κ n B Δ hq hκ)
    (staircase_gaussian_mellin f n B Δ hΔ)

/-- Substitute the precise negative-staircase formula of the pinned
colsMinus_eq theorem, using B = halfGap − t/2 − 1 and q = m − j. -/
theorem negativeStageHighestPoly_mellin {f : ℕ} (N : Fin f → ℕ) (κ : Fin f → ℕ → ℕ)
    (n m j halfGap t Δ : ℕ) (hΔ : 0 < Δ) (hrank : n + 1 = m - j)
    (hN : ∀ v, m - j < N v)
    (hκ : ∀ v h, κ v h =
      if h = m - j then halfGap - t / 2 - 1 else if h < m - j then Δ - 1 else 0) :
    AmbientMellinBridge (halfGap - t / 2 - 1) Δ (ambientHighestPoly N κ)
      (logRadius (q := n + 1) ∘ leadingSamples (fun v ↦ (hrank.trans_lt (hN v)).le)) := by
  apply ambientHighestPoly_mellin N κ n (halfGap - t / 2 - 1) Δ hΔ
    (fun v ↦ hrank.trans_lt (hN v))
  intro v h
  rw [hrank]
  exact hκ v h

/-- At the terminal stage q=0 the evaluated polynomial and the moment are one. -/
theorem ambientHighestPoly_mellin_zero {f : ℕ} (N : Fin f → ℕ) (κ : Fin f → ℕ → ℕ)
    (B Δ : ℕ) (hκ : ∀ v h, κ v h = multiplicity 0 B (Δ - 1) h) :
    AmbientMellinBridge B Δ (ambientHighestPoly N κ)
      (logRadius (q := 0) ∘ leadingSamples (fun v ↦ Nat.zero_le (N v))) := by
  refine ambientMellin_of_leading (fun v ↦ Nat.zero_le (N v)) B Δ (gaussianConfig f 0)
    (fun _ ↦ 1) (ambientHighestPoly N κ) logRadius
    (leadingSamples_preserving _) measurable_const ?_
    (archimedeanMellinBridge_empty B Δ (gaussianConfig f 0) logRadius)
  intro Z
  exact HookRH.PinnedHighestPolyPort.highestPoly_eval_at_zero N κ B (Δ - 1) hκ
    (fun v ↦ squareAssignment (Z v))

/-- The actual numerical formulas for negative descent supply the polynomial,
the ambient rank, and the staircase counts in the moment theorem. -/
theorem negativeColumns_gaussian_mellin {f : ℕ}
    (S : HookRH.PinnedStaircaseArithmetic.Data) (weight : Fin f → ℕ)
    (n j : ℕ) (hj : j ≤ S.m) (hn : n + 1 = S.m - j) :
    AmbientMellinBridge (S.halfGap - S.t / 2 - 1) S.gap
      (ambientHighestPoly (fun _ ↦ S.ambientRank) (fun v ↦ S.colsMinus j (weight v)))
      (logRadius (q := n + 1) ∘ leadingSamples
        (fun _ ↦ (hn.trans_lt (S.activeRank_lt_ambient j)).le)) := by
  have hΔ : 0 < S.gap := by
    have hh := S.k_add_t_add_one_le_halfGap
    change 0 < 2 * S.halfGap
    omega
  apply ambientHighestPoly_mellin _ _ n _ _ hΔ (fun _ ↦ hn.trans_lt (S.activeRank_lt_ambient j))
  intro v h
  rw [hn, S.colsMinus_eq j hj]

/-- The negative descent at its last stage has an empty active block. -/
theorem negativeColumns_gaussian_mellin_terminal {f : ℕ}
    (S : HookRH.PinnedStaircaseArithmetic.Data) (weight : Fin f → ℕ) :
    AmbientMellinBridge (S.halfGap - S.t / 2 - 1) S.gap
      (ambientHighestPoly (fun _ ↦ S.ambientRank) (fun v ↦ S.colsMinus S.m (weight v)))
      (logRadius (q := 0) ∘ leadingSamples (fun _ ↦ Nat.zero_le S.ambientRank)) := by
  apply ambientHighestPoly_mellin_zero
  intro v h
  rw [S.colsMinus_eq S.m le_rfl, Nat.sub_self]

end RelativeFock

#print axioms RelativeFock.ambientHighestPoly_eq_leading
#print axioms RelativeFock.ambientHighestPoly_mellin
#print axioms RelativeFock.negativeStageHighestPoly_mellin
#print axioms RelativeFock.ambientHighestPoly_mellin_zero
#print axioms RelativeFock.negativeColumns_gaussian_mellin
#print axioms RelativeFock.negativeColumns_gaussian_mellin_terminal
