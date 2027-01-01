import Pulse
namespace Pulse
open GramLift Finset
noncomputable section

def bonus (n : ℕ) (g : ℕ → ℝ) :=
  ∑ j ∈ band n 1, g j * ∑ i ∈ (band n 1).filter (strip n 1 1 j), g i

def joint (n : ℕ) (g : ℕ → ℝ) :=
  (∑ i ∈ band n 1, g i)^2 + bonus n g

theorem joint_eq (n : ℕ) (g : ℕ → ℝ) : Q n g g = joint n g := by
  unfold Q joint bonus
  simp only [sum_add_distrib,← sum_filter,mul_add,← sum_mul,sq]

theorem rescale (n : ℕ) (g : ℕ → ℝ) (h : ℝ) :
    Q n (fun i => h*g i) (fun i => h*g i) = h^2*joint n g := by
  rw [← joint_eq]
  unfold Q
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_assoc, mul_left_comm (h^2)]
  have t : ∑ i ∈ band n 1, (h*g i + if strip n 1 1 j i then h*g i else 0) =
      h * ∑ i ∈ band n 1, (g i + if strip n 1 1 j i then g i else 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    split <;> ring
  rw [t]
  ring

def signs (n : ℕ) (h : ℝ) := fun i => pulse n h i / h

theorem measure (n : ℕ) {h : ℝ} (hh : 0 < h) :
    |H n 1 1 - h^2*joint n (signs n h)| ≤ 8*h*n := by
  rw [← rescale,show (fun i => h*signs n h i) = pulse n h by
    funext i; unfold signs; field_simp]
  exact uniform n hh

theorem target (n : ℕ) {h c : ℝ} (hh : 0 < h)
    (hyp : |joint n (signs n h)| ≤ c*n/h) :
    |H n 1 1| ≤ (8+c)*h*n := by
  let x := h^2*joint n (signs n h)
  have hx : |x| ≤ c*n*h := by
    unfold x
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    apply (mul_le_mul_of_nonneg_left hyp (sq_nonneg h)).trans
    exact le_of_eq (by field_simp)
  have a : |H n 1 1 - x| ≤ 8*h*n := measure n hh
  have e := abs_add_le (H n 1 1 - x) x
  rw [sub_add_cancel] at e
  linarith
theorem back (n : ℕ) {h c : ℝ} (hh : 0 < h)
    (hyp : |H n 1 1| ≤ c*h*n) :
    |joint n (signs n h)| ≤ (8+c)*n/h := by
  have e := measure n hh
  have b := abs_sub (H n 1 1) (H n 1 1 - h^2*joint n (signs n h))
  rw [sub_sub_cancel,abs_mul,abs_of_nonneg (sq_nonneg h)] at b
  rw [le_div_iff₀ hh,← mul_le_mul_iff_right₀ hh]
  linarith

theorem pulseMass (n : ℕ) (g : ℕ → ℝ) :
    |Q n g g| ≤ 2*(mass n g)^2 := by
  unfold Q
  apply (abs_sum_le_sum_abs _ _).trans
  rw [show 2*(mass n g)^2 = mass n g * (2*mass n g) by ring]
  unfold mass
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  split
  · rw [← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  · simp; linarith [abs_nonneg (g i)]

theorem countTransfer (n : ℕ) {h L : ℝ} (hh : 0 < h)
    (hyp : mass n (pulse n h) ≤ L) :
    |H n 1 1| ≤ 8*h*n + 2*L^2 := by
  let x := Q n (pulse n h) (pulse n h)
  have m : 0 ≤ mass n (pulse n h) := sum_nonneg fun _ _ => abs_nonneg _
  have b : |x| ≤ 2*L^2 := (pulseMass n _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ m hyp 2) (by norm_num))
  have e := abs_add_le (H n 1 1 - x) x
  rw [sub_add_cancel] at e
  exact e.trans (add_le_add (uniform n hh) b)
end
#print axioms back
#print axioms pulseMass
#print axioms countTransfer
#print axioms joint_eq
#print axioms rescale
#print axioms measure
#print axioms target
end Pulse
