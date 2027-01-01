import Mathlib
namespace TurnCost
open Finset

noncomputable def turn (a b : ℝ) := (|a|+|b|-|a+b|)/2

theorem same (a b : ℝ) (u : 0 ≤ a*b) : turn a b = 0 := by
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
  all_goals first | (have : a = 0 ∨ b = 0 := by
                        by_contra! h
                        exact (not_lt_of_ge u) (by first | exact mul_neg_of_pos_of_neg (lt_of_le_of_ne ha (Ne.symm h.1)) (lt_of_le_of_ne hb h.2) | exact mul_neg_of_neg_of_pos (lt_of_le_of_ne ha h.1) (lt_of_le_of_ne hb (Ne.symm h.2)))
                     rcases this with rfl|rfl <;> simp [turn]) | (unfold turn; grind)
theorem reverse (a b : ℝ) (u : a*b < 0) : turn a b = min |a| |b| := by
  rcases mul_neg_iff.mp u with ⟨h,g⟩|⟨h,g⟩ <;> unfold turn <;> grind

theorem geometry (x y z : ℝ) :
    turn (y-x) (z-y) = max 0 (max (min x z-y) (y-max x z)) := by
  unfold turn
  grind

theorem insertPoint (x y z a b e t : ℝ) (he : 0 ≤ e) (ht : 0 ≤ t)
    (ha : |a-x| ≤ e) (hb : |b-z| ≤ e) :
    ∃ c : ℝ, |c-y| ≤ e+t ∧
      |c-a| + |b-c| ≤ |b-a| + 2*max 0 (turn (y-x) (z-y)-t) := by
  let d := max 0 (turn (y-x) (z-y)-t)
  have hd : 0 ≤ d := le_max_left _ _
  have lo : min a b - d ≤ y + (e+t) := by
    dsimp [d]; rw [geometry]; grind
  have hi : y - (e+t) ≤ max a b + d := by
    dsimp [d]; rw [geometry]; grind
  refine ⟨max (min a b-d) (y-(e+t)), ?_, ?_⟩
  · grind
  · change _ ≤ |b-a| + 2*d
    grind

theorem crossing (x z a b h : ℝ) (u : |z-x| = h)
    (v : |a-x| ≤ h/4) (w : |b-z| ≤ h/4) : h/2 ≤ |b-a| := by grind

theorem cube (d t : ℝ) (hd : 0 ≤ d) (ht : 0 < t) :
    max 0 (d-t) * t^2 ≤ d^3 := by
  rcases le_total d t with u|u
  · rw [max_eq_left (by linarith : d-t ≤ 0), zero_mul]; positivity
  · rw [max_eq_right (by linarith : 0 ≤ d-t)]
    calc
      _ ≤ d*d^2 := mul_le_mul (by linarith) (by gcongr) (sq_nonneg _) hd
      _ = _ := by ring

theorem slice {ι : Type} (s : Finset ι) (d : ι → ℝ) (t : ℝ)
    (hd : ∀ i ∈ s, 0 ≤ d i) (ht : 0 < t) :
    (∑ i ∈ s, max 0 (d i-t)) * t^2 ≤ ∑ i ∈ s, (d i)^3 := by
  rw [sum_mul]
  exact sum_le_sum fun i hi => cube _ _ (hd i hi) ht

theorem ratio : (64:ℝ)^2 < 2*49^2 := by norm_num

theorem finish (p h V C T : ℝ) (hh : 0 ≤ h) (u : p*(h/2) ≤ V)
    (v : V ≤ C+2*T) : p*h^2 ≤ 2*h*C+4*h*T := by
  nlinarith [mul_le_mul_of_nonneg_left (u.trans v) hh]
theorem rankSplit (B K q E : ℝ) (a : B = K*q+E) (b : 0 ≤ E) :
    K*q ≤ B ∧ (0 ≤ K*q → E ≤ B) := by constructor <;> grind

theorem tailBudget (B K h q E : ℝ) (k : 0 < K) (e : 0 ≤ E)
    (u : B = K*q+E) (v : 4*B ≤ K*h) : q ≤ h/4 := by
  apply le_of_mul_le_mul_left _ k
  linarith

theorem earlyBound (B q K E M : ℝ) (u : B = K*q+E)
    (e : 0 ≤ E) (m : 1 ≤ M) : M*K*q+E ≤ M*B := by
  rw [u]; nlinarith

theorem rankTest (p h C A B K M : ℝ) (hh : 0 ≤ h)
    (u : p*(h/2) ≤ C+2*(A+B)) (v : C+2*(A+B) ≤ M*K*h) :
    p*h^2 ≤ 2*M*K*h^2 := by
  nlinarith [mul_le_mul_of_nonneg_left (u.trans v) hh]
end TurnCost
#print axioms TurnCost.same
#print axioms TurnCost.reverse
#print axioms TurnCost.geometry
#print axioms TurnCost.insertPoint
#print axioms TurnCost.crossing
#print axioms TurnCost.cube
#print axioms TurnCost.slice
#print axioms TurnCost.ratio
#print axioms TurnCost.finish
#print axioms TurnCost.rankSplit
#print axioms TurnCost.tailBudget
#print axioms TurnCost.earlyBound
#print axioms TurnCost.rankTest
