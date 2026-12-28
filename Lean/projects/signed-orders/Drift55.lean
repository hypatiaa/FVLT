import Mathlib.NumberTheory.Harmonic.ZetaAsymp
open Filter Topology
noncomputable section
namespace Drift55
def c : ℝ := 3 * (1 + Real.eulerMascheroniConstant + Real.log 3 / 2)
theorem c_pos : 0 < c := by
  unfold c
  have h := Real.one_half_lt_eulerMascheroniConstant
  have hl := Real.log_pos (show (1:ℝ) < 3 by norm_num)
  linarith

def reg (s : ℂ) := if s = 1 then 1 else (s-1) * riemannZeta s
def e (s : ℂ) := Complex.exp (-s * (Real.log 3 : ℂ))
def den (s : ℂ) := s * (1-e s) * reg s
def mellin (s : ℂ) := 1 / (s * (1-e s) * riemannZeta s)
lemma reg_at : reg 1 = 1 := by simp [reg]
lemma reg_deriv : HasDerivAt reg (Real.eulerMascheroniConstant : ℂ) 1 := by
  rw [hasDerivAt_iff_tendsto_slope]
  apply tendsto_riemannZeta_sub_one_div.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change s ≠ 1 at hs
  rw [slope_def_field,reg_at,reg,ite_eq_right hs]
  have := sub_ne_zero.mpr hs
  field_simp
lemma e_one : e 1 = 1/3 := by
  unfold e
  rw [neg_mul,one_mul,Complex.exp_neg,← Complex.ofReal_exp,Real.exp_log (by norm_num)]
  norm_num
lemma den_one : den 1 = 2/3 := by
  unfold den
  rw [e_one, reg_at]
  norm_num
theorem inv_deriv : HasDerivAt (fun s => (den s)⁻¹) (-(c:ℂ)/2) 1 := by
  have hi := hasDerivAt_id' (1 : ℂ)
  have he : HasDerivAt e (e 1 * (-1 * (Real.log 3 : ℂ))) 1 :=
    (hi.neg.mul_const _).cexp
  have hd := (hi.mul (he.const_sub 1)).mul reg_deriv
  have hne : den 1 ≠ 0 := by rw [den_one]; norm_num
  convert hd.inv hne using 1
  · rfl
  change -(c:ℂ)/2 = -((1*(1-e 1) + 1 * -(e 1 * (-1 * (Real.log 3 : ℂ)))) * reg 1 +
      1 * (1-e 1) * ↑Real.eulerMascheroniConstant) / (den 1)^2
  rw [e_one,reg_at,den_one]
  unfold c
  push_cast
  ring
theorem second_coeff :
    Tendsto (fun s : ℂ => (mellin s - (3/2)*(s-1))/(s-1)^2)
      (𝓝[≠] 1) (𝓝 (-(c:ℂ)/2)) := by
  apply (hasDerivAt_iff_tendsto_slope.mp inv_deriv).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change s ≠ 1 at hs
  have h := sub_ne_zero.mpr hs
  rw [slope_def_field,den_one]
  have he : den s = (s-1) * (s*(1-e s)*riemannZeta s) := by
    rw [den,reg,ite_eq_right hs]; ring
  rw [he,mellin,mul_inv]
  simp only [one_div]
  field_simp

#print axioms c_pos
#print axioms second_coeff
end Drift55
