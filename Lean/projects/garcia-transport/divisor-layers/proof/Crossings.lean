import Cores
namespace AtlasPairs.SupercharUnconditional.FixedHeight.Crossings
open Finset Sweep
noncomputable section

def old (n : ℕ) := ∑ a ∈ Ico 1 n, if n < 2*a then gate 1 a else 0
def impulse (n : ℕ) := ((n:ℝ)-1)*gate 1 n - 2*old n
def scale (n : ℕ) := (n:ℝ)*((n:ℝ)+1)

theorem step_tooth {a n : ℕ} (ha : 0 < a) (hn : 0 < n) :
    scale n * (Sweep.tooth 1 (n+1) a - Sweep.tooth 1 n a) =
    -2 * (if n < 2*a then gate 1 a else 0) := by
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  have ht : (0:ℝ) < n := by exact_mod_cast hn
  unfold scale Sweep.tooth
  push_cast
  by_cases h : n < 2*a
  · have hu : 0 ≤ 2/((n:ℝ)+1) - 1/a := by
      apply sub_nonneg.mpr
      rw [div_le_div_iff₀ hp (by positivity),one_mul]
      exact_mod_cast (show n+1 ≤ 2*a from h)
    have hv : 0 ≤ 2/(n:ℝ) - 1/a := by
      apply sub_nonneg.mpr
      rw [div_le_div_iff₀ hp ht,one_mul]
      exact_mod_cast h.le
    rw [max_eq_left hu,max_eq_left hv,ite_eq_left h]
    field_simp
    ring
  · have hv : 2/(n:ℝ) - 1/a ≤ 0 := by
      apply sub_nonpos.mpr
      rw [div_le_div_iff₀ ht hp,one_mul]
      exact_mod_cast le_of_not_gt h
    have hu : 2/((n:ℝ)+1) - 1/a ≤ 0 := by
      apply sub_nonpos.mpr
      rw [div_le_div_iff₀ (by positivity) hp,one_mul]
      exact_mod_cast (show 2*a ≤ n+1 by omega)
    rw [max_eq_right hu,max_eq_right hv,ite_eq_right h]
    ring

theorem entrance {n : ℕ} (hn : 0 < n) :
    scale n * Sweep.tooth 1 (n+1) n = ((n:ℝ)-1)*gate 1 n := by
  have ht : (0:ℝ) < n := by exact_mod_cast hn
  have hu : 0 ≤ 2/((n:ℝ)+1) - 1/n := by
    apply sub_nonneg.mpr
    rw [div_le_div_iff₀ ht (by positivity),one_mul]
    exact_mod_cast (show n+1 ≤ 2*n by omega)
  unfold scale Sweep.tooth
  push_cast
  rw [max_eq_left hu]
  field_simp
  ring

theorem increment {n : ℕ} (hn : 0 < n) :
    scale n * (Sweep.core 1 (n+1) - Sweep.core 1 n) = impulse n := by
  unfold Sweep.core
  rw [sum_Ico_succ_top (show 1 ≤ n from hn),add_sub_right_comm,mul_add,entrance hn,
    ← sum_sub_distrib,mul_sum]
  have he : (∑ a ∈ Ico 1 n, scale n * (Sweep.tooth 1 (n+1) a - Sweep.tooth 1 n a)) = -2 * old n := by
    unfold old
    rw [mul_sum]
    exact sum_congr rfl fun a ha => step_tooth (mem_Ico.mp ha).1 hn
  rw [he,impulse]
  ring

theorem strict_cross {n : ℕ} (hn : 0 < n) :
    Sweep.core 1 n * Sweep.core 1 (n+1) < 0 ↔
    Sweep.core 1 n * impulse n < -(scale n * (Sweep.core 1 n)^2) := by
  rw [← increment hn]
  have hs : 0 < scale n := by unfold scale; positivity
  rw [← mul_lt_mul_iff_right₀ hs]
  constructor <;> intro h <;> linarith

theorem nearby {b m : ℕ} (hb : 0 < b) (hm : 0 < m)
    (hx : Sweep.core 1 b * Sweep.core 1 m ≤ 0) :
    |Sweep.core 1 b| ≤ 3*|(b:ℝ)-m| / max (m:ℝ) b := by
  apply le_trans _ (drift 1 hm hb)
  have hs : (Sweep.core 1 b)^2 ≤ (Sweep.core 1 b - Sweep.core 1 m)^2 := by
    nlinarith [sq_nonneg (Sweep.core 1 m)]
  exact sq_le_sq.mp hs

theorem funded (X : ℕ) (s : Finset ℕ) (hs : s ⊆ Icc 1 X) (B M : ℕ → ℕ)
    (w : ℕ → ℝ) (D : ℝ) (hd : 0 ≤ D)
    (h : ∀ n ∈ s, 0 < B n ∧ 0 < M n ∧ Sweep.core 1 (B n) * Sweep.core 1 (M n) ≤ 0 ∧
      |w n| ≤ 1 ∧ |(B n:ℝ)-M n| * Real.sqrt n ≤ D * max (M n:ℝ) (B n)) :
    |∑ n ∈ s, w n * Sweep.core 1 (B n)| ≤ 6*D*Real.sqrt X := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ n ∈ s, 3*D*(1/Real.sqrt n) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hb,hm,hx,hw,hl⟩ := h n hn
      rw [abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) hw).trans
      apply (nearby hb hm hx).trans
      have ht : 0 < n := (mem_Icc.mp (hs hn)).1
      have hv : 0 < max (M n:ℝ) (B n) := lt_max_of_lt_left (by positivity)
      rw [mul_one_div,div_le_div_iff₀ hv (by positivity)]
      linarith
    _ ≤ _ := by
      rw [← mul_sum]
      have hz := (sum_le_sum_of_subset_of_nonneg hs (fun n _ _ =>
        show (0:ℝ) ≤ 1/Real.sqrt n by positivity)).trans (Mass.root_sum X)
      apply (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 3*D)).trans
      exact le_of_eq (by ring)

def energy (n : ℕ) := (n:ℝ) * (Sweep.core 1 n)^2
def carry (n : ℕ) := 4 * (old n + gate 1 n) * Sweep.core 1 n / ((n:ℝ)+1)
def loss (n : ℕ) := (Sweep.core 1 (n+1))^2 +
    (n:ℝ)*(Sweep.core 1 (n+1) - Sweep.core 1 n)^2

theorem loss_nonneg (n : ℕ) : 0 ≤ loss n := by unfold loss; positivity

theorem energy_step {n : ℕ} (hn : 0 < n) :
    2 * gate 1 n * Sweep.core 1 n =
      energy (n+1) - energy n + (carry n - loss n) := by
  have h := increment hn
  unfold scale impulse at h
  unfold energy carry loss
  push_cast
  field_simp
  linear_combination -2 * Sweep.core 1 n * h

theorem budget {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (u : ℕ → ℝ) :
    2 * (∑ n ∈ Ico a b, u n * (gate 1 n * Sweep.core 1 n)) =
      u b * energy b - u a * energy a +
      ∑ n ∈ Ico a b, (u n * (carry n - loss n) + (u n - u (n+1))*energy (n+1)) := by
  rw [mul_sum,← sum_Ico_sub (fun i => u i * energy i) hab,← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  have h := energy_step (ha.trans_le (mem_Ico.mp hn).1)
  linear_combination u n * h

end
end AtlasPairs.SupercharUnconditional.FixedHeight.Crossings
