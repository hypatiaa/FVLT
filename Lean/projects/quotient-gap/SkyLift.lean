import AxisDepth
import Mathlib
open ArithmeticFunction AxisDepth
noncomputable section
namespace SkyLift

def cusp (z : ℂ) := z/2-z^2/4

theorem gap (z w : ℂ) : cusp z - cusp w = (z-w)*(2-z-w)/4 := by
  unfold cusp
  ring

theorem injective (z w : ℂ) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (h : cusp z = cusp w) :
    z = w := by
  have e := gap z w
  rw [h,sub_self,eq_comm,div_eq_zero_iff] at e
  rcases e with e|e
  · rcases mul_eq_zero.mp e with v|v
    · exact sub_eq_zero.mp v
    · have a : z+w = 2 := by linear_combination -v
      have b := norm_add_le z w
      rw [a] at b
      norm_num at b
      linarith
  · norm_num at e

theorem orientation (z : ℂ) :
    (cusp z).im = (1-z.re)*z.im/2 := by
  rw [cusp,div_eq_mul_inv,div_eq_mul_inv,sq]
  simp [Complex.mul_im]
  ring

theorem sameSign (z : ℂ) (hz : ‖z‖ < 1) :
    (0 < (cusp z).im ↔ 0 < z.im) := by
  have p : 0 < 1-z.re := sub_pos.mpr (Complex.re_le_norm z |>.trans_lt hz)
  rw [orientation,div_pos_iff_of_pos_right (by norm_num : (0:ℝ)<2),mul_pos_iff_of_pos_left p]

theorem readout (z : ℂ) : (2*z + 4*cusp z)/3 = (4*z-z^2)/3 := by
  unfold cusp
  ring

def tooth (x : ℝ) := (4*Real.cos x-Real.cos (2*x))/3

theorem fourth (x : ℝ) : 1-tooth x = 2/3*(1-Real.cos x)^2 := by
  rw [tooth,Real.cos_two_mul]
  ring

theorem loss (x : ℝ) : |1-tooth x| ≤ x^4/6 := by
  rw [fourth,abs_of_nonneg (by positivity)]
  have l := Real.cos_le_one x
  have u := Real.one_sub_sq_div_two_le_cos (x := x)
  have b := pow_le_pow_left₀ (by linarith : 0 ≤ 1-Real.cos x)
    (by linarith : 1-Real.cos x ≤ x^2/2) 2
  nlinarith

def coeff (n a b : ℕ) : ℂ := (moebius a : ℂ) * (moebius b : ℂ) * strip n a b

theorem size (n a b : ℕ) : ‖coeff n a b‖ ≤ 2 := by
  have u (d : ℕ) : ‖(moebius d : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (abs_moebius_le_one (n := d))
  rw [coeff,norm_mul,norm_mul]
  have h : ‖strip n a b‖ ≤ 2 := by
    unfold strip
    split <;> norm_num
  exact (mul_le_mul (mul_le_mul (u a) (u b) (norm_nonneg _) (by norm_num)) h
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

def probe (V : Finset ℕ) (n : ℕ) (x : ℕ → ℝ) :=
  ∑ a ∈ V, ∑ b ∈ V, coeff n a b * (tooth (x a + x b) : ℂ)

theorem error (V : Finset ℕ) (n : ℕ) (x : ℕ → ℝ) (hn : 0 < n) (card : V.card ≤ n)
    (small : ∀ a ∈ V, ∀ b ∈ V, (x a + x b)^4 ≤ 1/(n:ℝ)) :
    ‖mass V n - probe V n x‖ ≤ (n:ℝ)/3 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [mass,probe,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _a ∈ V, ∑ _b ∈ V, (1/(3*(n:ℝ))) := by
      apply Finset.sum_le_sum
      intro a ha
      rw [← Finset.sum_sub_distrib]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro b hb
      change ‖coeff n a b - coeff n a b * (tooth (x a + x b) : ℂ)‖ ≤ _
      rw [← mul_one_sub,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      apply (mul_le_mul (size n a b) (loss (x a+x b)) (abs_nonneg _) (by norm_num)).trans
      apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (small a ha b hb)
        (by norm_num : (0:ℝ) ≤ 6)) (by norm_num : (0:ℝ) ≤ 2))
      exact le_of_eq (by ring)
    _ ≤ (n:ℝ)/3 := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      have c : (V.card:ℝ) ≤ n := by exact_mod_cast card
      calc
        _ ≤ (n:ℝ)*(n*(1/(3*(n:ℝ)))) := by gcongr
        _ = _ := by field_simp

theorem opposite (z : ℂ) : cusp z - cusp (-z) = z := by
  unfold cusp
  ring

theorem evenLeak (z : ℂ) : cusp z + cusp (-z) = -z^2/2 := by
  unfold cusp
  ring

theorem rotation (x : ℝ) :
    ((2*Complex.exp (x*Complex.I) + 4*cusp (Complex.exp (x*Complex.I)))/3).re = tooth x := by
  rw [readout,← Complex.exp_nat_mul]
  push_cast
  rw [← mul_assoc,← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_mul,div_eq_mul_inv]
  simp only [Complex.mul_re,Complex.sub_re,Complex.exp_ofReal_mul_I_re]
  simp [tooth]
  ring

def wave (V : Finset ℕ) (n : ℕ) (x : ℕ → ℝ) (k : ℝ) :=
  ∑ a ∈ V, ∑ b ∈ V, coeff n a b * (Real.cos (k*(x a+x b)) : ℂ)

theorem harmonics (V : Finset ℕ) (n : ℕ) (x : ℕ → ℝ) :
    3*probe V n x = 4*wave V n x 1-wave V n x 2 := by
  unfold probe wave
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  unfold tooth
  rw [one_mul]
  push_cast
  ring

theorem transfer (V : Finset ℕ) (n : ℕ) (x : ℕ → ℝ) (hn : 0 < n) (card : V.card ≤ n)
    (small : ∀ a ∈ V, ∀ b ∈ V, (x a + x b)^4 ≤ 1/(n:ℝ)) :
    |‖4*wave V n x 1-wave V n x 2‖ - 3*‖mass V n‖| ≤ n := by
  rw [← harmonics,norm_mul]
  have h := (abs_norm_sub_norm_le (mass V n) (probe V n x)).trans (error V n x hn card small)
  norm_num
  rw [abs_le] at h ⊢
  constructor <;> linarith

theorem axis (V : Finset ℕ) (n : ℕ) (x : ℕ → ℝ) (hn : 0 < n) (card : V.card ≤ n)
    (hv : ∀ a ∈ V, 1 < a ∧ Odd a) (d : ℕ → ℝ)
    (small : ∀ a ∈ V, ∀ b ∈ V, (x a + x b)^4 ≤ 1/(n:ℝ)) :
    |4*‖4*wave V n x 1-wave V n x 2‖ - 3*‖measure V (strip n) d 0‖| ≤ 4*(n:ℝ) := by
  rw [AxisDepth.recover V hv,norm_mul]
  have h := transfer V n x hn card small
  norm_num
  rw [abs_le] at h ⊢
  constructor <;> linarith

def mix (z : ℂ) : ℝ := ((2*z+4*cusp z)/3).re

theorem radial (z : ℂ) :
    3*(1-mix z) = 2*(1-z.re)^2 + (1-‖z‖^2) := by
  rw [mix,readout,Complex.sq_norm,Complex.normSq_apply,div_eq_mul_inv,sq z]
  simp [Complex.mul_re,Complex.sub_re]
  ring

theorem contrast (z : ℂ) : mix (-z) - (-mix z) = -2*(z^2).re/3 := by
  unfold mix
  rw [readout,readout,neg_sq,div_eq_mul_inv,div_eq_mul_inv]
  simp [Complex.mul_re,Complex.sub_re]
  ring

theorem penalty (x : ℝ) (h : x^2 ≤ 1/4) :
    1/3 ≤ -tooth x - ((-4)*Real.cos x-Real.cos (2*x))/3 := by
  unfold tooth
  linarith [Real.one_sub_sq_div_two_le_cos (x := 2*x)]

theorem interior (z : ℂ) :
    (1-‖z‖^2)/3 ≤ 1-mix z := by
  linarith [radial z,sq_nonneg (1-z.re)]

theorem coherent (V : Finset ℕ) (x : ℕ → ℝ) (K : ℕ → ℕ → ℝ)
    (base : ∀ a ∈ V, ∀ b ∈ V, 1 ≤ K a b)
    (small : ∀ a ∈ V, ∀ b ∈ V, (x a+x b)^4 ≤ 1) :
    (V.card:ℝ)^2 * (5/6) ≤ ∑ a ∈ V, ∑ b ∈ V, K a b * tooth (x a+x b) := by
  calc
    _ = ∑ _a ∈ V, ∑ _b ∈ V, (5/6:ℝ) := by simp; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      have v := (le_abs_self _).trans (loss (x a+x b))
      have l : 5/6 ≤ tooth (x a+x b) := by linarith [small a ha b hb]
      exact l.trans (le_mul_of_one_le_left (by linarith) (base a ha b hb))

def sky (V : Finset ℕ) (n : ℕ) (z : ℕ → ℂ) :=
  ∑ a ∈ V, ∑ b ∈ V, coeff n a b * (mix (z a*z b) : ℂ)

def debit (z : ℂ) : ℝ := 2*(1-z.re)^2 + (1-‖z‖^2)

theorem pairError (n a b : ℕ) (z : ℂ) (h : ‖z‖ ≤ 1) :
    ‖coeff n a b - coeff n a b * (mix z : ℂ)‖ ≤ 2/3 * debit z := by
  have s := sq_le_sq₀ (norm_nonneg z) (by norm_num : (0:ℝ) ≤ 1) |>.mpr h
  have p : 0 ≤ 1-mix z := by linarith [interior z]
  rw [← mul_one_sub,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg p,debit,← radial]
  apply (mul_le_mul_of_nonneg_right (size n a b) p).trans
  exact le_of_eq (by ring)

theorem totalError (V : Finset ℕ) (n : ℕ) (z : ℕ → ℂ) (h : ∀ a ∈ V, ‖z a‖ ≤ 1) :
    ‖mass V n - sky V n z‖ ≤ 2/3 * ∑ a ∈ V, ∑ b ∈ V, debit (z a*z b) := by
  rw [mass,sky,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a ha
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro b hb
  apply pairError
  rw [norm_mul]
  exact (mul_le_mul (h a ha) (h b hb) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem heightFloor (V : Finset ℕ) (z : ℕ → ℂ) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ a ∈ V, ‖z a‖ ≤ r) :
    (V.card:ℝ)^2*(1-r^4) ≤ ∑ a ∈ V, ∑ b ∈ V, debit (z a*z b) := by
  calc
    _ = ∑ _a ∈ V, ∑ _b ∈ V, (1-r^4) := by simp; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      have v : ‖z a*z b‖ ≤ r*r := by
        rw [norm_mul]
        exact mul_le_mul (h a ha) (h b hb) (norm_nonneg _) hr
      have u := pow_le_pow_left₀ (norm_nonneg _) v 2
      unfold debit
      nlinarith [sq_nonneg (1-(z a*z b).re)]

theorem budget (V : Finset ℕ) (n : ℕ) (z : ℕ → ℂ) (h : ∀ a ∈ V, ‖z a‖ ≤ 1)
    (C D : ℝ) (s : ‖sky V n z‖ ≤ C*n)
    (e : ∑ a ∈ V, ∑ b ∈ V, debit (z a*z b) ≤ D*n) :
    ‖mass V n‖ ≤ (C+2*D/3)*n := by
  have l := (abs_norm_sub_norm_le (mass V n) (sky V n z)).trans (totalError V n z h)
  linarith [le_abs_self (‖mass V n‖ - ‖sky V n z‖)]

end SkyLift
#print axioms SkyLift.pairError
#print axioms SkyLift.totalError
#print axioms SkyLift.heightFloor
#print axioms SkyLift.budget
#print axioms SkyLift.radial
#print axioms SkyLift.contrast
#print axioms SkyLift.penalty
#print axioms SkyLift.interior
#print axioms SkyLift.coherent
#print axioms SkyLift.opposite
#print axioms SkyLift.evenLeak
#print axioms SkyLift.rotation
#print axioms SkyLift.harmonics
#print axioms SkyLift.transfer
#print axioms SkyLift.axis
#print axioms SkyLift.gap
#print axioms SkyLift.injective
#print axioms SkyLift.orientation
#print axioms SkyLift.sameSign
#print axioms SkyLift.readout
#print axioms SkyLift.fourth
#print axioms SkyLift.loss
#print axioms SkyLift.size
#print axioms SkyLift.error
