import ScaleSpacing
import HighTail

noncomputable section
namespace SignedCut.Scales
open RHConnections.ArithmeticFourierInversion RHConnections.ArithmeticFourierShortBlocks
open RHConnections.CoherentEnergyBounds

/-- The signed sum of all sibling products on a tree split down to unit width. -/
inductive CrossTree (f : ℕ → ℝ) : ℕ → ℕ → ℝ → Prop
  | leaf (x : ℕ) : CrossTree f x 1 0
  | join {x h k : ℕ} {l r : ℝ}
      (left : CrossTree f x h l) (right : CrossTree f (x+h) k r) :
      CrossTree f x (h+k) (l+r+2*inc f x h*inc f (x+h) k)

theorem leaf_bounds {r : ℕ} (hr : 0 < r) {x n : ℕ} {t : ℝ}
    (tree : CrossTree (lane r) x n t) :
    0 ≤ (inc (lane r) x n)^2 - t ∧
    (inc (lane r) x n)^2 - t ≤ (↑((x+n)/r):ℝ) - ↑(x/r) := by
  induction tree with
  | leaf x =>
    have h := scalar_S_lipschitz 1 (x/r) ((x+1)/r) (Nat.div_le_div_right (by omega))
    have u : (x+1)/r ≤ x/r+1 := by
      calc
        _ ≤ (x+r)/r := Nat.div_le_div_right (by omega)
        _ = _ := Nat.add_div_right x hr
    have u' : (↑((x+1)/r):ℝ) ≤ ↑(x/r)+(1:ℝ) := by exact_mod_cast u
    have a := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at a
    rw [sub_zero]
    unfold inc lane
    exact ⟨sq_nonneg _,by nlinarith [abs_nonneg (S 1 ((x+1)/r)-S 1 (x/r))]⟩
  | @join x h k l z _ _ ih ik =>
    have eq : inc (lane r) x (h+k) = inc (lane r) x h + inc (lane r) (x+h) k := by
      unfold inc; rw [Nat.add_assoc]; ring
    rw [eq,← Nat.add_assoc]
    constructor <;> nlinarith [ih.1,ih.2,ik.1,ik.2]

theorem tail_reduction {X : ℕ} (hx : 1 ≤ X) (t : ℕ → ℝ)
    (tr : ∀ r ∈ Finset.Ioc 0 X, CrossTree (lane r) 0 X (t r)) :
    let balance := smaller X + ∑ r ∈ Finset.Ioc 0 X, j r * t r
    (-(X:ℝ))*(∑ r ∈ Finset.Ioc 0 X, (1:ℝ)/r) ≤ balance ∧
      balance ≤ ∑ r ∈ Finset.Ioc 0 X, (1:ℝ)/r := by
  have bounds := residual_bounds X hx
  simp only [RHConnections.CoherentEnergyMeasure.norm_sq_D_eq_coherent_energy
    (by decide : 1 ≤ 1),← at_self,cross] at bounds
  have z : S 1 0 = 0 := by simp [S]
  have per (r : ℕ) (h : r ∈ Finset.Ioc 0 X) :
      0 ≤ j r * S 1 (X/r) * S 1 (X/r) - j r * t r ∧
      j r * S 1 (X/r) * S 1 (X/r) - j r * t r ≤ (X:ℝ) * (1/(r:ℝ)) := by
    have hr := (Finset.mem_Ioc.mp h).1
    have a := leaf_bounds hr (tr r h)
    simp only [inc,lane,Nat.zero_add,Nat.zero_div,z,sub_zero,Nat.cast_zero] at a
    rw [mul_assoc,← pow_two,← mul_sub,mul_one_div]
    have b : (↑(X/r):ℝ) ≤ (X:ℝ)/r :=
      (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self X r)
    exact ⟨mul_nonneg (j_nonneg r) a.1,
      (mul_le_of_le_one_left a.1 (j_le_one r)).trans (a.2.trans b)⟩
  have l := Finset.sum_nonneg (s:=Finset.Ioc 0 X) (fun i hi => (per i hi).1)
  have u := Finset.sum_le_sum (s:=Finset.Ioc 0 X) (fun i hi => (per i hi).2)
  rw [Finset.sum_sub_distrib] at l u
  rw [← Finset.mul_sum] at u
  dsimp only
  constructor <;> linarith [bounds.1,bounds.2]
end SignedCut.Scales
