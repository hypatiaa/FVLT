import LiftCost
import GrowthPen
open Finset ArithmeticFunction
open scoped ArithmeticFunction Moebius
noncomputable section
namespace LogContrast

theorem repair (X Y : ℝ) :
    X^2+4*X*Y+Y^2+(X-Y)^2/2 = 3*(X+Y)^2/2 := by
  ring

theorem cheap (X Y B : ℝ) (h : (X-Y)^2 ≤ 2*B) :
    -(X^2+4*X*Y+Y^2) ≤ B := by
  nlinarith [repair X Y, sq_nonneg (X+Y)]

theorem reweight (V : Finset ℕ) (f : ℕ → ℝ) :
    (∑ a ∈ V, (moebius a : ℝ)*Real.log a*f a) =
    ∑ a ∈ V, ∑ t ∈ a.divisorsAntidiagonal,
      -(vonMangoldt t.1 * (moebius t.2 : ℝ))*f a := by
  apply sum_congr rfl
  intro a _
  rw [GrowthPen.growth, ← sum_mul, ← sum_neg_distrib]

theorem densityGap (L x y : ℝ) (hx : 0 < L+x) (hy : x < y) :
    0 < 1/(L+x)-1/(L+y) ∧
    1/(L+x)-1/(L+y) = (y-x)/((L+x)*(L+y)) := by
  have h : 0 < L+y := by linarith
  constructor
  · exact sub_pos.mpr (one_div_lt_one_div_of_lt hx (by linarith))
  · field_simp
    ring

theorem equalWidths (n d L : ℝ) :
    (11*n/10-n)/(d*L) - (8*n/5-3*n/2)/(d*L) = 0 := by
  rw [← sub_div]
  ring

theorem step (p q x y : ℝ) :
    p*x-q*y = p*(x-y)+(p-q)*y := by
  ring

theorem restore (m : ℕ) (p q Y : ℕ → ℝ) (Y0 : Y 0 = 0) :
    (∑ i ∈ range m, (p i-q i)*(Y (i+1)-Y i)) =
    (p m-q m)*Y m + ∑ i ∈ range m, ((p i-q i)-(p (i+1)-q (i+1)))*Y (i+1) := by
  induction m with
  | zero => simp [Y0]
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    ring

theorem budget (m : ℕ) (r Y : ℕ → ℝ) (B : ℝ) (Y0 : Y 0 = 0)
    (hm : 0 ≤ r m) (h : ∀ i, r (i+1) ≤ r i) (hb : ∀ i, |Y i| ≤ B) :
    |∑ i ∈ range m, r i*(Y (i+1)-Y i)| ≤ r 0 * B := by
  have t := restore m r (fun _ => 0) Y Y0
  simp only [sub_zero] at t
  rw [t]
  calc
    _ ≤ r m*B + ∑ i ∈ range m, (r i-r (i+1))*B := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hm]
        exact mul_le_mul_of_nonneg_left (hb m) hm
      · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
        intro i _
        have k := sub_nonneg.mpr (h i)
        rw [abs_mul, abs_of_nonneg k]
        exact mul_le_mul_of_nonneg_left (hb _) k
    _ = _ := by
      rw [← sum_mul, sum_range_sub']
      ring

theorem oddSignal (V : Finset ℕ) (h : ∀ a ∈ V, Odd a) (g : ℕ → ℂ) (z : ℂ) :
    (∑ a ∈ V, g a*(-z)^a) = -(∑ a ∈ V, g a*z^a) := by
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro a ha
  rw [(h a ha).neg_pow, mul_neg]

theorem locked (V : Finset ℕ) (h : ∀ a ∈ V, Odd a) (g : ℕ → ℂ) (z : ℂ) :
    (∑ a ∈ V, g a*(-z)^a)^2 = (∑ a ∈ V, g a*z^a)^2 := by
  rw [oddSignal V h, neg_sq]

end LogContrast

#print axioms LogContrast.repair
#print axioms LogContrast.cheap
#print axioms LogContrast.reweight
#print axioms LogContrast.densityGap
#print axioms LogContrast.equalWidths
#print axioms LogContrast.step
#print axioms LogContrast.restore
#print axioms LogContrast.budget
#print axioms LogContrast.oddSignal
#print axioms LogContrast.locked
