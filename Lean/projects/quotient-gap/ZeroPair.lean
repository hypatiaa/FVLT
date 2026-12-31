import CenterGrid
open Finset GrowthPen
noncomputable section
namespace ZeroPair

theorem positiveBlock (x y : ℝ) (hx : 1.05 ≤ x ∧ x ≤ 1.09)
    (hy : 1.26 ≤ y ∧ y ≤ 1.30) :
    x*x < 1.5 ∧ x*y < 1.5 ∧ 1.5 < y*y ∧ y*y < 2 := by
  have h := mul_le_mul hx.2 hy.2 (by linarith) (by norm_num)
  constructor
  · nlinarith
  constructor
  · linarith
  constructor <;> nlinarith

theorem negativeBlock (x y : ℝ) (hx : 1.10 ≤ x ∧ x ≤ 1.15)
    (hy : 1.45 ≤ y ∧ y ≤ 1.50) :
    x*x < 1.5 ∧ 1.5 < x*y ∧ x*y < 2 ∧ 2 < y*y := by
  have h := mul_le_mul hx.2 hy.2 (by linarith) (by norm_num)
  have l := mul_le_mul hx.1 hy.1 (by norm_num) (by linarith)
  constructor
  · nlinarith
  constructor
  · linarith
  constructor
  · linarith
  nlinarith

theorem responses (t : ℝ) :
    t^2-2*t^2+2*t^2 = t^2 ∧ t^2-4*t^2+t^2 = -2*t^2 := by
  constructor <;> ring

theorem zero (M t : ℝ) : M + (-M) + t + (-t) = 0 := by ring

theorem baseline (n m L C : ℝ) (hm : 0 ≤ m) (hn : m ≤ n)
    (hl : |L| ≤ 4*n*m) (hc : |C| ≤ 2*m^2) :
    |L+C| ≤ 6*n*m := by
  refine (abs_add_le _ _).trans ?_
  nlinarith

theorem bracket (D L R t : ℝ) (h : |D| ≤ t^2) :
    (0 ≤ D+L+t^2 ∨ 0 ≤ D-L+t^2) ∧
    (D+R-2*t^2 ≤ 0 ∨ D-R-2*t^2 ≤ 0) := by
  rw [abs_le] at h
  constructor <;> by_cases q : 0 ≤ L
  · left; linarith
  · right; linarith
  · by_cases s : 0 ≤ R
    · right; nlinarith
    · left; nlinarith
  · by_cases s : 0 ≤ R
    · right; nlinarith
    · left; nlinarith

theorem crossing (f : ℕ → ℝ) (C : ℝ) (T : ℕ)
    (hC : 0 ≤ C) (h0 : f 0 ≤ 0) (ht : 0 ≤ f T)
    (step : ∀ i < T, |f (i+1)-f i| ≤ C) :
    ∃ j ≤ T, |f j| ≤ C := by
  induction T with
  | zero => exact ⟨0,le_rfl,abs_le.mpr (by constructor <;> linarith)⟩
  | succ t ih =>
    by_cases q : 0 ≤ f t
    · obtain ⟨j,hj,e⟩ := ih q (fun i hi => step i (by omega))
      exact ⟨j,by omega,e⟩
    · have v := abs_le.mp (step t (by omega))
      exact ⟨t+1,le_rfl,abs_le.mpr (by constructor <;> linarith)⟩

theorem selectPair (f g : ℕ → ℝ) (C : ℝ) (T : ℕ) (hc : 0 ≤ C)
    (start : f 0 = g 0) (hf : 0 ≤ f T) (hg : g T ≤ 0)
    (sf : ∀ i < T, |f (i+1)-f i| ≤ C) (sg : ∀ i < T, |g (i+1)-g i| ≤ C) :
    ∃ j ≤ T, |f j| ≤ C ∨ |g j| ≤ C := by
  by_cases h : f 0 ≤ 0
  · obtain ⟨j,hj,e⟩ := crossing f C T hc h hf sf
    exact ⟨j,hj,Or.inl e⟩
  · have aux (i : ℕ) (hi : i < T) : |-g (i+1) - -g i| ≤ C := by
      rw [show -g (i+1) - -g i = -(g (i+1)-g i) by ring,abs_neg]
      exact sg i hi
    obtain ⟨j,hj,e⟩ := crossing (fun i => -g i) C T hc (by linarith)
      (by linarith) aux
    exact ⟨j,hj,Or.inr (by simpa using e)⟩

variable {ι : Type}
theorem perturb (S : Finset ι) (K : ι → ι → ℝ) (sym : ∀ a b, K a b = K b a)
    (g v : ι → ℝ) :
    form S K (g+v) (g+v) - form S K g g = 2*form S K g v + form S K v v := by
  have h := swap S K sym v g
  unfold form at *
  simp only [Pi.add_apply,mul_add,sum_add_distrib,add_mul]
  linarith

theorem jump (n H L C : ℝ) (hh : 0 ≤ H) (hn : H ≤ n)
    (hl : |L| ≤ 20*n*H) (hc : |C| ≤ 2*H^2) : |L+C| ≤ 22*n*H := by
  refine (abs_add_le _ _).trans ?_
  nlinarith

theorem equivalent (x y E : ℝ) (h : |y-x| ≤ E) : abs (abs y - abs x) ≤ E :=
  (abs_abs_sub_abs_le _ _).trans h

end ZeroPair
#print axioms ZeroPair.positiveBlock
#print axioms ZeroPair.negativeBlock
#print axioms ZeroPair.responses
#print axioms ZeroPair.zero
#print axioms ZeroPair.baseline
#print axioms ZeroPair.bracket
#print axioms ZeroPair.crossing
#print axioms ZeroPair.selectPair
#print axioms ZeroPair.perturb
#print axioms ZeroPair.jump
#print axioms ZeroPair.equivalent
