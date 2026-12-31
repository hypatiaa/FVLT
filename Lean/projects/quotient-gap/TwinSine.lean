import CharClock
open Finset Real
noncomputable section
namespace TwinSine

theorem boxes (q t : ℤ) (hq : 0 < q) (h : -4*q ≤ t ∧ t ≤ 4*q) :
    CharClock.box q t + CharClock.box (5*q) t = 2 + CharClock.box q t := by
  have e : CharClock.box (5*q) t = 2 := by
    unfold CharClock.box
    split_ifs <;> omega
  rw [e,add_comm]

theorem emptyImages (t : ℝ) (j : ℤ) (ht : |t| ≤ 4) (hj : j ≠ 0) :
    5 < |t+12*j| := by
  rw [abs_le] at ht
  rcases lt_or_gt_of_ne hj with h|h
  · have he : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    exact lt_of_lt_of_le (by linarith : 5 < -(t+12*j)) (neg_le_abs _)
  · have he : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    exact lt_of_lt_of_le (by linarith : 5 < t+12*j) (le_abs_self _)

theorem addition (x : ℝ) :
    sin x + sin (5*x) = 2*sin (3*x)*cos (2*x) := by
  rw [show 5*x = 3*x+2*x by ring, Real.sin_add]
  have h := Real.sin_sub (3*x) (2*x)
  rw [show 3*x-2*x = x by ring] at h
  rw [h]
  ring

theorem oddCos (x : ℝ) (h : cos (6*x) = 0) :
    2*sin (3*x)*cos (2*x) = 2*sin (4*x)*cos (3*x) := by
  have e := Real.sin_add (6*x) x
  have f := Real.sin_sub (6*x) x
  rw [h] at e f
  have a := Real.sin_add (4*x) (3*x)
  have b := Real.sin_sub (4*x) (3*x)
  rw [show 4*x+3*x = 6*x+x by ring,e] at a
  rw [show 4*x-3*x = x by ring] at b
  rw [← addition,show 5*x = 6*x-x by ring,f]
  linarith

theorem oddSample (k : ℕ) (h : Odd k) :
    sin (π*k/12) + sin (5*(π*k/12)) = 2*sin (π*k/3)*cos (π*k/4) := by
  have hc : cos (6*(π*k/12)) = 0 := by
    obtain ⟨j,hj⟩ := h
    rw [hj]
    push_cast
    rw [show 6*(π*(2*(j:ℝ)+1)/12) = j*π + π/2 by ring,cos_add]
    simp
  rw [addition,oddCos _ hc,show 4*(π*k/12) = π*k/3 by ring,
    show 3*(π*k/12) = π*k/4 by ring]

theorem grid (j : ℤ) (u : ℝ) (h : 0 ≤ u ∧ u < 2) :
    2*(j:ℝ) ≤ 2*j+u ∧ 2*(j:ℝ)+u < 2*(j+1:ℤ) := by
  push_cast
  constructor <;> linarith

theorem distinct (j k : ℤ) (u v : ℝ) (hu : 0 ≤ u ∧ u < 2)
    (hv : 0 ≤ v ∧ v < 2) (h : 2*(j:ℝ)+u = 2*(k:ℝ)+v) :
    j = k ∧ u = v := by
  have hj := grid j u hu
  have hk := grid k v hv
  have e : j = k := by
    by_contra hh
    rcases lt_or_gt_of_ne hh with a|a
    · have : ((j+1:ℤ):ℝ) ≤ k := by exact_mod_cast a
      linarith
    · have : ((k+1:ℤ):ℝ) ≤ j := by exact_mod_cast a
      linarith
  subst k
  exact ⟨rfl,by linarith⟩

theorem average (S : Finset ℕ) (f : ℕ → ℝ) (W E : ℝ)
    (h : ∀ j ∈ S, |f j-W| ≤ E) :
    |∑ j ∈ S, f j - S.card*W| ≤ S.card*E := by
  have a : |∑ j ∈ S, (f j-W)| ≤ ∑ _j ∈ S, E :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)
  simpa [sum_sub_distrib] using a

theorem stable (a b W E : ℝ) (h : |a-W| ≤ E) (g : |b-W| ≤ E) :
    |a-b| ≤ 2*E := by
  rw [abs_le] at h g ⊢
  constructor <;> linarith

open MeasureTheory

theorem tile (f : ℝ → ℝ) (hf : Continuous f) (a : ℝ) (m : ℕ) :
    (∑ j ∈ range m, ∫ u in (0:ℝ)..2, f (u+(a+2*j))) =
      ∫ t in a..(a+2*m), f t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,intervalIntegral.integral_comp_add_right]
    rw [zero_add,intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
    push_cast
    rw [show a+2*((m:ℝ)+1) = 2+(a+2*m) by ring]

theorem integrate (f : ℝ → ℝ) (hf : Continuous f) (a : ℝ) (m : ℕ)
    (W E : ℝ) (h : ∀ u ∈ Set.Icc (0:ℝ) 2,
      |(∑ j ∈ range m, f (u+(a+2*j))) - W| ≤ E) :
    |(∫ t in a..(a+2*m), f t) - 2*W| ≤ 2*E := by
  let g : ℝ → ℝ := fun u => ∑ j ∈ range m, f (u+(a+2*j))
  have hg : Continuous g := by unfold g; fun_prop
  have e : (∫ u in (0:ℝ)..2, g u) = ∫ t in a..(a+2*m), f t := by
    unfold g
    rw [intervalIntegral.integral_finsetSum]
    · exact tile f hf a m
    · intro j _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  have l := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 2)
    (continuous_const.intervalIntegrable _ _ : IntervalIntegrable (fun _ => W-E) volume 0 2)
    (hg.intervalIntegrable _ _) (fun u hu => by have p : |g u-W| ≤ E := h u hu; linarith [abs_le.mp p])
  have r := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 2)
    (hg.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _ : IntervalIntegrable (fun _ => W+E) volume 0 2)
    (fun u hu => by have p : |g u-W| ≤ E := h u hu; linarith [abs_le.mp p])
  rw [e,intervalIntegral.integral_const] at l r
  simp only [sub_zero,smul_eq_mul] at l r
  rw [abs_le]
  constructor <;> linarith
theorem kernelStep (t y : ℝ) :
    2*sin y*cos (t*y) = sin ((t+1)*y) - sin ((t-1)*y) := by
  rw [add_mul,sub_mul,one_mul,Real.sin_add,Real.sin_sub]
  ring

theorem kernelSum (m : ℕ) (a y : ℝ) :
    2*sin y*(∑ j ∈ range m, cos ((a+2*j)*y)) =
      sin ((a+2*m-1)*y) - sin ((a-1)*y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,mul_add,ih,kernelStep]
    push_cast
    rw [show a+2*((m:ℝ)+1)-1 = a+2*m+1 by ring]
    ring

theorem shiftKernel (m : ℕ) (u y : ℝ) :
    sin y*(∑ j ∈ range m, cos ((u-m+2*j)*y)) =
      sin (m*y)*cos ((u-1)*y) := by
  have h := kernelSum m (u-m) y
  rw [show u-(m:ℝ)+2*m-1 = (u-1)+m by ring,
      show u-(m:ℝ)-1 = (u-1)-m by ring,add_mul,sub_mul (u-1),Real.sin_add,Real.sin_sub] at h
  linarith

theorem shiftGap (m : ℕ) (u v y : ℝ) :
    sin y*((∑ j ∈ range m, cos ((u-m+2*j)*y)) -
      ∑ j ∈ range m, cos ((v-m+2*j)*y)) =
      sin (m*y)*(cos ((u-1)*y)-cos ((v-1)*y)) := by
  rw [mul_sub,shiftKernel,shiftKernel,mul_sub]
end TwinSine
#print axioms TwinSine.boxes
#print axioms TwinSine.emptyImages
#print axioms TwinSine.addition
#print axioms TwinSine.oddCos
#print axioms TwinSine.oddSample
#print axioms TwinSine.grid
#print axioms TwinSine.distinct
#print axioms TwinSine.average
#print axioms TwinSine.stable
#print axioms TwinSine.tile
#print axioms TwinSine.integrate
#print axioms TwinSine.kernelStep
#print axioms TwinSine.kernelSum
#print axioms TwinSine.shiftKernel
#print axioms TwinSine.shiftGap
