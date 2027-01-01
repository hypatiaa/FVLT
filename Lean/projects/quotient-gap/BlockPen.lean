import Mathlib
namespace BlockPen

theorem band (x y X U H : ℝ) (a : X < x) (b : x ≤ U)
    (c : y < x) (d : x ≤ y+H) : X-H < y ∧ y < U := by
  constructor <;> linarith

theorem adjacent (x z a H : ℝ) (l : a < x) (r : x ≤ a+H)
    (o : x ≤ z) (w : z-x ≤ H) : a < z ∧ z ≤ a+2*H := by
  constructor <;> linarith

theorem owner (i j lo hi : ℕ) (a : i ≤ lo) (b : lo ≤ i)
    (c : j ≤ lo) (d : lo ≤ j) (e : hi ≤ i+1) :
    i = j ∧ hi ≤ j+1 := by omega

theorem nowrap (x y a H : ℝ) (l : a < x) (r : x ≤ a+2*H)
    (s : a-H ≤ y) (t : y < a+2*H) : -2*H < x-y ∧ x-y ≤ 3*H := by
  constructor <;> linarith

theorem uniqueLift (u H : ℝ) (k : ℤ) (h : 0 < H)
    (a : -2*H < u) (b : u ≤ 3*H)
    (c : 0 < u-3*H*k) (d : u-3*H*k < H) : k = 0 := by
  by_contra e
  rcases lt_or_gt_of_ne e with l|r
  · have t : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    nlinarith [mul_le_mul_of_nonneg_left t h.le]
  · have t : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    nlinarith [mul_le_mul_of_nonneg_left t h.le]

theorem phase (a b c d x y z w t : ℝ) :
    a*(x-t)+b*(y-t)+c*(z-t)+d*(w-t) =
    a*x+b*y+c*z+d*w-(a+b+c+d)*t := by ring

theorem balance (a b c d L : ℤ) (l : -L ≤ d) (r : d ≤ L) :
    a+b+c+d = 0 ↔ d = -(a+b+c) ∧ -(3*L) ≤ a+b+c ∧ a+b+c ≤ 3*L := by omega

theorem noAlias (m L N j : ℤ) (a : -4*L ≤ m) (b : m ≤ 4*L)
    (h : 4*L < N) (t : m = N*j) : m = 0 := by
  rcases lt_trichotomy j 0 with u|u|u
  · nlinarith [mul_le_mul_of_nonneg_left (show j ≤ -1 by omega) (show 0 ≤ N by omega)]
  · simp [t,u]
  · nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ j by omega) (show 0 ≤ N by omega)]

theorem budget (H X N e : ℝ) (h : 1 ≤ H)
    (n : N*H ≤ 2*X) (p : 0 ≤ N) (u : e ≤ 1/(4*H^3)) :
    N*(3*H)*(3*H)^4*(2^4*4*2^3*e) ≤ 62208*X*H := by
  have t := (le_div_iff₀ (by positivity : 0 < 4*H^3)).mp u
  have k := mul_le_mul_of_nonneg_left t (show 0 ≤ N*H^2 by positivity)
  nlinarith [mul_le_mul_of_nonneg_right n (show 0 ≤ H by linarith)]


theorem filterTurns (z : ℂ) (n : ℕ) (a : z^n = 1) (b : z ≠ 1) :
    ∑ j ∈ Finset.range n, z^j = 0 := by
  have h := geom_sum_mul z n
  rw [a, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr b)


theorem quarter (i a b c d : ℂ) (h : i^2 = -1) :
    (i*a)*(i*b)*(i*c)*(i*d) = a*b*c*d := by
  calc
    _ = (i^2)^2*(a*b*c*d) := by ring
    _ = _ := by rw [h]; ring

theorem shifted (a b c d : ℤ) :
    (4*a+1)+(4*b+1)+(4*c+1)+(4*d+1) = 0 ↔ a+b+c+d = -1 := by omega

theorem irreducibleSum (a b c : ℤ) :
    4*a+1 ≠ 0 ∧ (4*a+1)+(4*b+1) ≠ 0 ∧ (4*a+1)+(4*b+1)+(4*c+1) ≠ 0 := by omega

theorem resonance (a b c d : ℤ) (h : a+b+c+d = -1) :
    (4*a+1)+(4*b+1)+(4*c+1) = -(4*d+1) := by omega


theorem pairFlip (i a b : ℂ) (h : i^2 = -1) :
    (i*a)*(i*b) = -(a*b) := by
  calc
    _ = i^2*(a*b) := by ring
    _ = _ := by rw [h]; ring

theorem pairIndex (a b c d : ℤ) (h : a+b+c+d = -1) :
    c+d = -1-(a+b) ∧ 2*(c+d)+1 = -(2*(a+b)+1) := by omega

theorem pairSquare (s : Finset ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ s, ∑ k ∈ s, f j * star (f k)) =
    (∑ j ∈ s, f j) * star (∑ k ∈ s, f k) := by
  simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

end BlockPen
#print axioms BlockPen.band
#print axioms BlockPen.adjacent
#print axioms BlockPen.owner
#print axioms BlockPen.nowrap
#print axioms BlockPen.uniqueLift
#print axioms BlockPen.phase
#print axioms BlockPen.balance
#print axioms BlockPen.noAlias
#print axioms BlockPen.budget
#print axioms BlockPen.filterTurns
#print axioms BlockPen.quarter
#print axioms BlockPen.shifted
#print axioms BlockPen.irreducibleSum
#print axioms BlockPen.resonance
#print axioms BlockPen.pairFlip
#print axioms BlockPen.pairIndex
#print axioms BlockPen.pairSquare
