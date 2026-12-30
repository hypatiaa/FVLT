import SharedPrice

namespace OrientedClock

theorem shift (a b : ℝ) (ha : 132/10000 ≤ a) (ha' : a ≤ 134/10000)
    (hb : 132/10000 ≤ b) (hb' : b ≤ 134/10000) :
    1 < 77*a ∧ 83*a*(97*b) < 3/2 ∧ 91*a*(91*b) < 3/2 ∧
    3/2 < 91*a*(97*b) ∧ 97*a*(97*b) < 2 ∧ 83*a-77*a = 97*a-91*a := by
  have lo := mul_le_mul ha hb (by norm_num) (by linarith)
  have hi := mul_le_mul ha' hb' (by linarith) (by norm_num)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by ring⟩

theorem alternative (w a b c d k : ℤ) :
    (w-2*(c+d)) - (w-2*(a+d)-k^2) - (w-2*(c+b)-k^2) +
    (w-2*(a+b)-(k+k)^2) = -2*k^2 := SharedPrice.swapFour w a b c d k

theorem cut (i j x y q : ℤ) (r s : ℝ) (hq : 0 < q)
    (hx : 0 ≤ x) (hx' : x < q) (hy : 0 ≤ y) (hy' : y < q)
    (hr : 0 ≤ r) (hr' : r < 1) (hs : 0 ≤ s) (hs' : s < 1)
    (h : x < y ↔ r < s) :
    (q*i+x < q*j+y ↔ (i : ℝ)+r < (j : ℝ)+s) := by
  rcases lt_trichotomy i j with l|e|g
  · have a := mul_le_mul_of_nonneg_left (show i+1 ≤ j by omega) hq.le
    have b : (i : ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
    exact iff_of_true (by linarith) (by linarith)
  · subst j
    simpa only [add_lt_add_iff_left] using h
  · have a := mul_le_mul_of_nonneg_left (show j+1 ≤ i by omega) hq.le
    have b : (j : ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
    exact iff_of_false (by linarith) (by linarith)

theorem strip (a b q : ℤ) (x y : ℝ)
    (h : a < q-b ↔ x < 1-y) (l : -q-b < a ↔ -1-y < x) :
    (|a+b| < q ↔ |x+y| < 1) := by
  rw [abs_lt, abs_lt]
  constructor
  · intro h'
    exact ⟨by linarith [l.mp (by omega)], by linarith [h.mp (by omega)]⟩
  · intro h'
    have h1 := l.mpr (by linarith)
    have h2 := h.mpr (by linarith)
    omega

theorem phase (x y : ℝ) :
    (x^2+y^2)^2 = (x^2-y^2)^2+(2*x*y)^2 := by ring

theorem split (a b c : ℝ) :
    (a+b+c)^2 + (a-b)^2+(b-c)^2+(c-a)^2 = 3*(a^2+b^2+c^2) := by ring

theorem tail {α : Type} (I : Finset α) (w x y : α → ℝ) (N D : ℝ)
    (hw : ∀ i ∈ I, |w i| ≤ 2)
    (he : (∑ i ∈ I, ((x i)^2+(y i)^2)) ≤ N*D) :
    |∑ i ∈ I, w i * ((x i)^2-(y i)^2)| ≤ 2*(N*D) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [abs_mul]
  apply mul_le_mul (hw i hi) _ (abs_nonneg _) (by norm_num)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x i),sq_nonneg (y i)]

theorem abel (m : ℕ) (w P : ℕ → ℝ) :
    (∑ i ∈ Finset.range m, w i * (P (i+1) - P i)) =
    w m * P m - w 0 * P 0 +
    ∑ i ∈ Finset.range m, (w i - w (i+1)) * P (i+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

theorem lift (W low high D B : ℝ) (h : W = low+high)
    (hh : |high| ≤ 2*D) (hl : |low| ≤ B) : |W| ≤ B+2*D := by
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add hl hh)

end OrientedClock
#print axioms OrientedClock.shift
#print axioms OrientedClock.alternative
#print axioms OrientedClock.cut
#print axioms OrientedClock.strip
#print axioms OrientedClock.phase
#print axioms OrientedClock.split
#print axioms OrientedClock.tail
#print axioms OrientedClock.abel
#print axioms OrientedClock.lift
