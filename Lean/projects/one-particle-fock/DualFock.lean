import FockCheck

namespace FVLT.DualFock
noncomputable section
open Finset FockCheck
open scoped ComplexConjugate

variable {N : ℕ} [NeZero N]

/-- All signed bins of exact top conductor; the period must be positive. -/
def primitive (N : ℕ) [NeZero N] : Finset (ZMod N) :=
  univ.filter fun k => k.val.Coprime N

def amplitude (x : ZMod N → ℂ) (k : ZMod N) : ℂ := ZMod.dft x k / N

/-- Mask Fourier bins and reconstruct the signal by inverse DFT. -/
def projection (s : Finset (ZMod N)) (x : ZMod N → ℂ) : ZMod N → ℂ :=
  ZMod.dft.symm (fun k => if k ∈ s then ZMod.dft x k else 0)

def topProjection (x : ZMod N → ℂ) := projection (primitive N) x
def fullEnergy (x : ZMod N → ℂ) : ℝ := ∑ t, ‖topProjection x t‖ ^ 2

/-- Parseval for the unnormalized negative-sign forward DFT and counting measure. -/
theorem bin_parseval (x : ZMod N → ℂ) :
    ∑ k, ‖ZMod.dft x k‖ ^ 2 = (N : ℝ) * ∑ t, ‖x t‖ ^ 2 := by
  have inv (t : ZMod N) : ∑ k, ZMod.stdAddChar (t*k) * ZMod.dft x k = (N:ℂ) * x t := by
    have h := congrFun (ZMod.dft.symm_apply_apply x) t
    rw [ZMod.invDFT_apply] at h
    simp only [smul_eq_mul] at h
    simp_rw [mul_comm t]
    rw [← h,← mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)),one_mul]
  have phase (t : ZMod N) : conj (ZMod.stdAddChar (-t)) = ZMod.stdAddChar t := by
    rw [AddChar.map_neg_eq_inv,ZMod.stdAddChar_apply,← Circle.coe_inv,Circle.coe_inv_eq_conj]
    simp
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
  simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  calc
    _ = ∑ k : ZMod N, ∑ t : ZMod N, conj (x t) * (ZMod.stdAddChar (t*k) * ZMod.dft x k) := by
      apply sum_congr rfl
      intro k _
      conv_lhs => lhs; rw [ZMod.dft_apply]
      simp only [smul_eq_mul,map_sum,map_mul,phase,sum_mul]
      apply sum_congr rfl
      intros
      ring
    _ = _ := by
      rw [sum_comm]
      simp_rw [← mul_sum,inv]
      rw [mul_sum]
      apply sum_congr rfl
      intros
      ring

theorem projection_amplitude (s : Finset (ZMod N)) (x : ZMod N → ℂ) (k : ZMod N) :
    amplitude (projection s x) k = if k∈s then amplitude x k else 0 := by
  simp only [amplitude,projection,LinearEquiv.apply_symm_apply]
  split_ifs <;> simp

/-- The occupation sum selects the masked one-particle state, including phase. -/
theorem sector_intertwines (s : Finset (ZMod N)) (x : ZMod N → ℂ) :
    ∑ i ∈ s, number i (oneParticle (amplitude x)) =
      oneParticle (amplitude (projection s x)) := by
  rw [sector_oneParticle]
  exact congrArg oneParticle (funext fun k => (projection_amplitude s x k).symm)

theorem sector_energy (s : Finset (ZMod N)) (x : ZMod N → ℂ) :
    ∑ t, ‖projection s x t‖^2 = (N:ℝ) * ∑ k ∈ s, ‖amplitude x k‖^2 := by
  have h := bin_parseval (projection s x)
  simp only [projection,LinearEquiv.apply_symm_apply] at h
  have cast_pos : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have scale (k : ZMod N) :
      ‖(if k∈s then ZMod.dft x k else 0)‖^2 =
      (N:ℝ)^2 * (if k∈s then ‖amplitude x k‖^2 else 0) := by
    split_ifs
    · simp only [amplitude,norm_div,Complex.norm_natCast]
      field_simp
    · simp
  simp_rw [scale] at h
  rw [← mul_sum] at h
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter] at h
  change _ = (N:ℝ)*_
  apply mul_left_cancel₀ (ne_of_gt cast_pos)
  simpa only [projection,pow_two,mul_assoc] using h.symm

theorem full_energy_all_bins (x : ZMod N → ℂ) :
    fullEnergy x = (N:ℝ) * ∑ k ∈ primitive N, ‖amplitude x k‖^2 :=
  sector_energy (primitive N) x

/-- Real coefficient pairing on degree-one monomials, valid for every finite label type. -/
def coefficientForm {ι : Type*} [Fintype ι] [DecidableEq ι] (f g : Poly ι) : ℝ :=
  (∑ k : ι, conj (f.coeff (Finsupp.single k 1)) * g.coeff (Finsupp.single k 1)).re

theorem energy_number_form (x : ZMod N → ℂ) :
    fullEnergy x = (N:ℝ) * coefficientForm (oneParticle (amplitude x))
      (∑ i ∈ primitive N, number i (oneParticle (amplitude x))) := by
  rw [full_energy_all_bins,sector_oneParticle]
  congr 1
  simp only [coefficientForm,coeff_oneParticle,Complex.re_sum]
  trans ∑ k : ZMod N, if k∈primitive N then ‖amplitude x k‖^2 else 0
  · simp
  · apply sum_congr rfl
    intro k _
    split_ifs
    · rw [← Complex.normSq_eq_conj_mul_self]
      exact Complex.sq_norm _
    · simp

/-- The independent conductor-1001 instance uses all primitive Fourier bins. -/
theorem energy_number_form_1001 (x : ZMod 1001 → ℂ) :
    fullEnergy x = 1001 * coefficientForm (oneParticle (amplitude x))
      (∑ i ∈ primitive 1001, number i (oneParticle (amplitude x))) := energy_number_form x

/-- Product amplitudes have multiplicative mass on a rectangular set of labels. -/
theorem product_mass {ι κ : Type*} (s : Finset ι) (t : Finset κ) (a : ι → ℂ) (b : κ → ℂ) :
    (∑ k ∈ s ×ˢ t, ‖a k.1 * b k.2‖^2) =
      (∑ i ∈ s, ‖a i‖^2) * (∑ j ∈ t, ‖b j‖^2) := by
  rw [sum_product,sum_mul]
  simp only [norm_mul,mul_pow,mul_sum]

end
end FVLT.DualFock
