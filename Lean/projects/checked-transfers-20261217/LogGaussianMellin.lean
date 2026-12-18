module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.MellinTransform

/-! The Gaussian kernel on the logarithmic line and its Mellin transform. -/

@[expose] public section

open Complex MeasureTheory Set

namespace FVLT.LogGaussianMobius

theorem integrable_log_gaussian_line (s : ℂ) :
    Integrable (fun t : ℝ => Complex.exp (-(t : ℂ)^2 + s*(t : ℂ))) := by
  simpa only [one_mul, neg_one_mul, add_zero] using
    (integrable_cexp_quadratic (b := (1 : ℂ)) (by norm_num) s 0)

theorem integral_log_gaussian_line (s : ℂ) :
    (∫ t : ℝ, Complex.exp (-(t : ℂ)^2 + s*(t : ℂ))) =
      (Real.sqrt Real.pi : ℂ) * Complex.exp (s^2/4) := by
  have h := integral_cexp_quadratic (b := (-1 : ℂ)) (by norm_num) s 0
  have hroot : (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ)^(1/2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  rw [hroot]
  simpa only [neg_one_mul, add_zero, neg_neg, div_one, zero_sub, mul_neg, mul_one, div_neg]
    using h

noncomputable def logGaussianKernel (u : ℝ) : ℂ :=
  Complex.exp (-(Real.log u : ℂ)^2)

theorem logGaussianKernel_ofReal (u : ℝ) :
    logGaussianKernel u = (Real.exp (-(Real.log u)^2) : ℂ) := by
  simp only [logGaussianKernel, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow]

private theorem log_gaussian_exp_substitution (s : ℂ) (t : ℝ) :
    Real.exp t • (logGaussianKernel (Real.exp t) * (Real.exp t : ℂ)^(s-1)) =
      Complex.exp (-(t : ℂ)^2 + s*(t : ℂ)) := by
  have hp : 0 < Real.exp t := Real.exp_pos _
  rw [logGaussianKernel, Real.log_exp, Complex.real_smul,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
    ← Complex.ofReal_log hp.le, Real.log_exp, Complex.ofReal_exp,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

theorem integrableOn_log_gaussian_mellin (s : ℂ) :
    IntegrableOn (fun u : ℝ => logGaussianKernel u * (u : ℂ)^(s-1)) (Ioi 0) := by
  apply (integrable_comp_exp (fun u : ℝ => logGaussianKernel u * (u : ℂ)^(s-1))).mp
  simpa only [log_gaussian_exp_substitution] using integrable_log_gaussian_line s

theorem integral_log_gaussian_mellin (s : ℂ) :
    (∫ u : ℝ in Ioi 0, logGaussianKernel u * (u : ℂ)^(s-1)) =
      (Real.sqrt Real.pi : ℂ) * Complex.exp (s^2/4) := by
  rw [← integral_comp_exp (fun u : ℝ => logGaussianKernel u * (u : ℂ)^(s-1))]
  simpa only [log_gaussian_exp_substitution] using integral_log_gaussian_line s

theorem mellin_logGaussianKernel (s : ℂ) :
    mellin logGaussianKernel s = (Real.sqrt Real.pi : ℂ) * Complex.exp (s^2/4) := by
  simpa only [mellin, smul_eq_mul, mul_comm] using integral_log_gaussian_mellin s

#print axioms integral_log_gaussian_line
#print axioms integrableOn_log_gaussian_mellin
#print axioms mellin_logGaussianKernel

end FVLT.LogGaussianMobius
