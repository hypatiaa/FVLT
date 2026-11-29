import FVLTArtanhRemainderV1

/-! Domain-scoped exact relative-error certificates for the kernel Vernier scalar. -/
namespace FVLT.VernierErrorV1
open VernierZetaV1 ArtanhRemainderV1
noncomputable section

def relativeError (N : ℕ) : ℝ := (zeta N-(N:ℝ)⁻¹)/(N:ℝ)⁻¹

theorem reciprocal_bound_identity (N : ℕ) (hN : 2≤N) :
    ((N:ℝ)⁻¹)^2/(3*(1-((N:ℝ)⁻¹)^2)) = 1/(3*((N:ℝ)^2-1)) := by
  have hn := shell_gt_one N hN
  have hn0 : (N:ℝ) ≠ 0 := by linarith
  have hd : (N:ℝ)^2-1 ≠ 0 := by nlinarith
  have hx := reciprocal_domain N hN
  have hi : 1-((N:ℝ)⁻¹)^2 ≠ 0 := by nlinarith [hx.1,hx.2]
  field_simp

theorem relative_error_bounds (N : ℕ) (hN : 2≤N) :
    0≤relativeError N ∧ relativeError N≤1/(3*((N:ℝ)^2-1)) := by
  have hx := reciprocal_domain N hN
  have h := relative_remainder ((N:ℝ)⁻¹) hx.1 hx.2
  rw [reciprocal_bound_identity N hN] at h
  exact h

theorem zeta_enclosure (N : ℕ) (hN : 2≤N) :
    (N:ℝ)⁻¹≤zeta N ∧ zeta N≤(N:ℝ)⁻¹+(N:ℝ)⁻¹/(3*((N:ℝ)^2-1)) := by
  have hx := reciprocal_domain N hN
  have h := relative_error_bounds N hN
  change 0≤(zeta N-(N:ℝ)⁻¹)/(N:ℝ)⁻¹ ∧
    (zeta N-(N:ℝ)⁻¹)/(N:ℝ)⁻¹≤1/(3*((N:ℝ)^2-1)) at h
  have hl := (absolute_remainder ((N:ℝ)⁻¹) (le_of_lt hx.1) hx.2).1
  change 0≤zeta N-(N:ℝ)⁻¹ at hl
  have hu := (div_le_iff₀ hx.1).mp h.2
  constructor
  · linarith
  · have he : (1/(3*((N:ℝ)^2-1)))*(N:ℝ)⁻¹ = (N:ℝ)⁻¹/(3*((N:ℝ)^2-1)) := by ring
    linarith

theorem precision_certificate (N : ℕ) (hN : 2≤N) (eps : ℝ)
    (hcert : 1 < eps*(3*((N:ℝ)^2-1))) : relativeError N < eps := by
  have hn := shell_gt_one N hN
  have hd : 0 < 3*((N:ℝ)^2-1) := by nlinarith
  exact lt_of_le_of_lt (relative_error_bounds N hN).2 ((div_lt_iff₀ hd).mpr hcert)

theorem large_shell_precision (N : ℕ) (hN : 5040≤N) :
    relativeError N < (14:ℝ)/1000000000 := by
  apply precision_certificate N (by omega)
  have hn : (5040:ℝ)≤N := by exact_mod_cast hN
  nlinarith

theorem factorial_precision (k : ℕ) (hk : 7≤k) :
    relativeError (Nat.factorial k) < (14:ℝ)/1000000000 := by
  apply large_shell_precision
  calc
    5040 = Nat.factorial 7 := by norm_num
    _ ≤ Nat.factorial k := Nat.monotone_factorial hk

end
end FVLT.VernierErrorV1
