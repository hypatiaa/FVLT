import RowMirror
namespace OrbitSign

def det (p q u v : ℤ) : ℤ := (u*p)*(v*(-q)) - (u*q)*(v*p)

theorem orient (p q u v : ℤ) : det p q u v = -(2*p*q)*(u*v) := by
  unfold det
  ring

theorem sign (p q : ℤ) (hp : 0 < p) (hq : 0 < q) :
    det p q 1 1 < 0 ∧ det p q (-1) (-1) = det p q 1 1 := by
  simp only [orient]
  constructor
  · simp only [mul_one]
    exact neg_neg_of_pos (by positivity)
  · ring

theorem restored (p q u v : ℤ) (hp : 0 < p) (hq : 0 < q) :
    (det p q u v : ℚ) / (-(2*(p : ℚ)*q)) = (u : ℚ)*v := by
  rw [orient]
  push_cast
  have h : -(2*(p : ℚ)*q) ≠ 0 := by
    apply neg_ne_zero.mpr
    positivity
  exact mul_div_cancel_left₀ _ h

theorem collision :
    (1*(330-1) : ℤ) = 329 ∧ (1*(330+1) : ℤ) = 331 ∧
    (5*(66-5) : ℤ) = 305 ∧ (5*(66+5) : ℤ) = 355 ∧
    det 330 1 1 1 = -660 ∧ det 66 5 1 1 = -660 ∧
    (129+133 : ℤ) = 60+202 ∧
    4*(216 : ℤ)^2 < 2*329*331 ∧ 4*(216 : ℤ)^2 < 2*305*355 := by
  norm_num [det]

theorem blind (F : ℤ → ℤ → ℤ) :
    ¬ (F (det 330 1 1 1) (129+133) = -1 ∧ F (det 66 5 1 1) (60+202) = 1) := by
  norm_num [det]
  omega

theorem annihilate {A : Type} [AddCommGroup A] (F : ℤ → ℤ → A) :
    -F (det 330 1 1 1) (129+133) + F (det 66 5 1 1) (60+202) = 0 := by
  norm_num [det]

theorem cost {ι : Type} (S : Finset ι) (x y : ι → ℝ)
    (hx : ∀ i ∈ S, |x i| ≤ 4) (hy : ∀ i ∈ S, |y i| ≤ 4) :
    |∑ i ∈ S, (x i + y i)| ≤ 8 * (S.card : ℝ) := by
  calc
    _ ≤ ∑ i ∈ S, |x i + y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, (8 : ℝ) := by
      apply Finset.sum_le_sum
      intro i h
      linarith [abs_add_le (x i) (y i), hx i h, hy i h]
    _ = _ := by simp [mul_comm]

end OrbitSign
#print axioms OrbitSign.orient
#print axioms OrbitSign.sign
#print axioms OrbitSign.restored
#print axioms OrbitSign.collision
#print axioms OrbitSign.blind
#print axioms OrbitSign.annihilate
#print axioms OrbitSign.cost
