import GrowthPen
open Finset GrowthPen
noncomputable section
namespace CenterGrid

theorem drift (n x y a b : ℝ) (hx : |x| ≤ 2*n) (hb : |b| ≤ 2*n)
    (ha : |a-x| ≤ 4) (hy : |b-y| ≤ 4) :
    |a*b-x*y| ≤ 16*n := by
  rw [show a*b-x*y = (a-x)*b+x*(b-y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have u := mul_le_mul ha hb (abs_nonneg b) (by norm_num)
  have v := mul_le_mul hx hy (abs_nonneg _) (by linarith [abs_nonneg x])
  linarith

theorem crossing (n x y a b t : ℝ) (hx : |x| ≤ 2*n) (hb : |b| ≤ 2*n)
    (ha : |a-x| ≤ 4) (hy : |b-y| ≤ 4)
    (h : x*y ≤ t ∧ t ≤ a*b ∨ a*b ≤ t ∧ t ≤ x*y) :
    |x*y-t| ≤ 16*n := by
  have v := abs_le.mp (drift n x y a b hx hb ha hy)
  rw [abs_le]
  rcases h with h | h <;> constructor <;> linarith

theorem width (n x y z t : ℝ) (hn : 0 < n) (hx : n ≤ x)
    (hy : |x*y-t| ≤ 16*n) (hz : |x*z-t| ≤ 16*n) : y-z ≤ 32 := by
  rw [abs_le] at hy hz
  apply le_of_mul_le_mul_left _ (show 0 < x by linarith)
  linarith

variable {ι : Type}
theorem mixed (S : Finset ι) (K : ι → ι → ℝ) (sym : ∀ a b, K a b = K b a)
    (g v : ι → ℝ) :
    form S K g g = form S K (g-v) (g-v) + 2*form S K g v - form S K v v := by
  have h := swap S K sym v g
  unfold form at *
  simp only [Pi.sub_apply,mul_sub,sum_sub_distrib,sub_mul]
  linarith

theorem replace (S : Finset ι) (K : ι → ι → ℝ) (sym : ∀ a b, K a b = K b a)
    (g v w : ι → ℝ) (E : ℝ)
    (h : ∀ a ∈ S, |∑ b ∈ S, K a b * (w-v) b| ≤ E) :
    |form S K (g-v) (g-v) - form S K (g-w) (g-w)| ≤
      (∑ a ∈ S, |((g-v)+(g-w)) a|)*E := by
  apply transfer S K sym
  rw [show g-v-(g-w) = w-v by abel]
  exact h

theorem budget (g v : ι → ℝ) (S : Finset ι) (C : ℝ)
    (hg : ∀ i ∈ S, |g i| ≤ 1) (hv : ∀ i ∈ S, |v i| ≤ C) :
    ∑ i ∈ S, ((g-v) i)^2 ≤ S.card*(1+C)^2 := by
  calc
    _ ≤ ∑ _i ∈ S, (1+C)^2 := by
      apply sum_le_sum
      intro i hi
      have h := (abs_sub _ _).trans (add_le_add (hg i hi) (hv i hi))
      rw [Pi.sub_apply, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h _
    _ = _ := by simp

theorem floorBound (S : Finset ι) (u f m : ι → ℝ) (n : ℝ)
    (h : |∑ i ∈ S, m i*f i| ≤ n) (hc : (S.card : ℝ) ≤ n)
    (hr : ∀ i ∈ S, |m i*(n*u i-f i)| ≤ 1) (hn : 0 < n) :
    |∑ i ∈ S, m i*u i| ≤ 2 := by
  have e : |∑ i ∈ S, m i*(n*u i-f i)| ≤ n := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hr).trans ?_)
    simpa using hc
  simp only [mul_sub, sum_sub_distrib, mul_left_comm (m _) n, ← mul_sum] at e
  rw [abs_le] at h e ⊢
  constructor
  · apply le_of_mul_le_mul_left _ hn
    linarith
  · apply le_of_mul_le_mul_left _ hn
    linarith

theorem carry (P R C E n : ℝ) (he : |E| ≤ C*n) (h : |P+R| ≤ C*n) :
    |P+R+E| ≤ (2*C)*n := by
  exact (abs_add_le _ _).trans (by linarith)

theorem interval (a b u v : ℝ) (ha : 0 ≤ a-u) (ha' : a-u < 1)
    (hb : 0 ≤ b-v) (hb' : b-v < 1) :
    |(b-a)-(v-u)| < 1 := by
  rw [abs_lt]
  constructor <;> linarith

theorem increment (a b u v : ℝ) (ha : 0 ≤ a-u) (ha' : a-u < 1)
    (hb : 0 ≤ b-v) (hb' : b-v < 1) (step : |b-a| ≤ 1) :
    |v-u| < 2 := by
  have h := abs_lt.mp (interval a b u v ha ha' hb hb')
  rw [abs_le] at step
  rw [abs_lt]
  constructor <;> linarith

theorem cell (u v : ℤ) (h : |(v:ℝ)-(u:ℝ)| < 2) :
    v-u = -1 ∨ v-u = 0 ∨ v-u = 1 := by
  have e : |v-u| < 2 := by exact_mod_cast h
  rw [abs_lt] at e
  omega

theorem stripCost (S : Finset ι) (K : ι → ι → ℝ) (sym : ∀ a b, K a b = K b a)
    (u v : ι → ℝ) (hu : ∀ i ∈ S, |u i| ≤ 2) (hv : ∀ i ∈ S, |v i| ≤ 2)
    (h : ∀ a ∈ S, |∑ b ∈ S, K a b * (u-v) b| ≤ 2) :
    |form S K u u - form S K v v| ≤ 8*(S.card : ℝ) := by
  refine (transfer S K sym u v 2 h).trans ?_
  have hh : ∑ i ∈ S, |(u+v) i| ≤ ∑ _i ∈ S, (4 : ℝ) := by
    apply sum_le_sum
    intro i hi
    exact (abs_add_le _ _).trans (by linarith [hu i hi,hv i hi])
  simp only [sum_const,nsmul_eq_mul] at hh
  linarith
end CenterGrid
#print axioms CenterGrid.drift
#print axioms CenterGrid.crossing
#print axioms CenterGrid.width
#print axioms CenterGrid.mixed
#print axioms CenterGrid.replace
#print axioms CenterGrid.budget
#print axioms CenterGrid.floorBound
#print axioms CenterGrid.carry
#print axioms CenterGrid.interval
#print axioms CenterGrid.increment
#print axioms CenterGrid.cell
#print axioms CenterGrid.stripCost
