import GapRefresh

namespace GlobalSlope

theorem polar (U V : ℝ) : (U+V)^2-(U-V)^2 = 4*U*V := by ring

theorem reflect (x y w : ℝ) :
    max 0 (min x (-y) - max (x-w) (-y-w)) = max 0 (w-|x+y|) := by
  rcases le_total x (-y) with h|h
  · rw [min_eq_left h, max_eq_right (by linarith : x-w ≤ -y-w), abs_of_nonpos (by linarith : x+y ≤ 0)]
    congr 1
    ring
  · rw [min_eq_right h, max_eq_left (by linarith : -y-w ≤ x-w), abs_of_nonneg (by linarith : 0 ≤ x+y)]
    congr 1
    ring

theorem hinge (h d t : ℝ) (ht : 0 < t) (ha : d ≤ h ∨ h+t ≤ d) :
    max 0 (h+t-d) - max 0 (h-d) = t * (if d ≤ h then 1 else 0) := by
  rcases ha with h1|h1
  · rw [ite_eq_left h1, max_eq_right (by linarith : 0 ≤ h+t-d), max_eq_right (by linarith : 0 ≤ h-d)]
    ring
  · rw [ite_eq_right (by linarith : ¬ d ≤ h), max_eq_left (by linarith : h+t-d ≤ 0),
        max_eq_left (by linarith : h-d ≤ 0)]
    ring

theorem secant {α : Type} (I : Finset α) (c d : α → ℝ) (M h t : ℝ)
    (ht : 0 < t) (ha : ∀ i ∈ I, d i ≤ h ∨ h+t ≤ d i) :
    t*M^2 + (∑ i ∈ I, c i * max 0 (h+t-d i)) - (∑ i ∈ I, c i * max 0 (h-d i)) =
    t*(M^2 + ∑ i ∈ I, c i * (if d i ≤ h then 1 else 0)) := by
  rw [add_sub_assoc, ← Finset.sum_sub_distrib, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← mul_sub, hinge h (d i) t ht (ha i hi)]
  ring

theorem fringe (h d t : ℝ) (ht : 0 < t) :
    |max 0 (h+t-d) - max 0 (h-d) - t*(if d ≤ h then 1 else 0)| ≤
    if h < d ∧ d < h+t then t else 0 := by
  by_cases hp : h < d ∧ d < h+t
  · rw [ite_eq_left hp, ite_eq_right (not_le.mpr hp.1), max_eq_left (by linarith [hp.1] : h-d ≤ 0),
        max_eq_right (by linarith [hp.2] : 0 ≤ h+t-d), abs_le]
    constructor <;> linarith [hp.1,hp.2]
  · rw [ite_eq_right hp, hinge h d t ht (by by_cases h' : d ≤ h; exact Or.inl h'; exact Or.inr (le_of_not_gt fun he => hp ⟨lt_of_not_ge h',he⟩)), sub_self, abs_zero]

theorem fringeSum {α : Type} (I : Finset α) (c d : α → ℝ) (h t : ℝ)
    (ht : 0 < t) (hc : ∀ i ∈ I, |c i| ≤ 1) :
    |∑ i ∈ I, c i * (max 0 (h+t-d i) - max 0 (h-d i) - t*(if d i ≤ h then 1 else 0))| ≤
    ∑ i ∈ I, (if h < d i ∧ d i < h+t then t else 0) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hc i hi)).trans (fringe h (d i) t ht)

theorem transfer (W A n C : ℝ) (hn : 0 < n)
    (he : |A-W/(8*n)| ≤ 1/4) (h : |A| ≤ C) : |W| ≤ (8*C+2)*n := by
  have e : |W/(8*n)| ≤ C+1/4 := by
    rw [abs_le] at he h ⊢
    constructor <;> linarith
  rw [abs_div, abs_of_pos (by positivity : 0 < 8*n), div_le_iff₀ (by positivity : 0 < 8*n)] at e
  nlinarith

theorem merge (l r x y u v : ℤ) :
    2*(l+r+y*u) - (x+u)*(y+v) =
    (2*l-x*y)+(2*r-u*v)+(y*u-x*v) := by ring

theorem closePath (M S : ℤ) :
    (2*S-M*0) + M*M + M*M = 2*(M^2+S) := by ring

theorem quarters (q d : ℝ) :
    (d + (q^2-d)) - (-d + (-q^2+d)) = 2*q^2 := by ring

theorem envelope (a b x y c : ℝ)
    (hp : 0 ≤ a+b+2*x-(y+2*c)) (hm : 0 ≤ a+b-2*x+(y-2*c)) :
    2*c ≤ a+b := by linarith

theorem traceCost {α : Type} (I : Finset α) (a b c : α → ℝ) (m k T : ℝ)
    (hp : ∀ i ∈ I, 2*c i ≤ a i+b i)
    (hc : (∑ i ∈ I, c i) = m*(k-1)/8)
    (ht : (∑ i ∈ I, a i) + (∑ i ∈ I, b i) ≤ T) :
    m*(k-1)/4 ≤ T := by
  have h := Finset.sum_le_sum hp
  rw [← Finset.mul_sum, hc, Finset.sum_add_distrib] at h
  linarith

theorem terminal (m : ℤ) :
    m^2 + 2*(-m)^2 + 2*2*m*(-m) = -m^2 := by
  exact GapRefresh.terminal m

end GlobalSlope
#print axioms GlobalSlope.polar
#print axioms GlobalSlope.reflect
#print axioms GlobalSlope.hinge
#print axioms GlobalSlope.secant
#print axioms GlobalSlope.fringe
#print axioms GlobalSlope.fringeSum
#print axioms GlobalSlope.transfer
#print axioms GlobalSlope.merge
#print axioms GlobalSlope.closePath
#print axioms GlobalSlope.quarters
#print axioms GlobalSlope.envelope
#print axioms GlobalSlope.traceCost
#print axioms GlobalSlope.terminal
