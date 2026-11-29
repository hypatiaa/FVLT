import FVLTVernierErrorV1
import Mathlib.Analysis.SpecificLimits.Basic

/-! Formal natural-shell and factorial-shell Vernier asymptotics. -/
namespace FVLT.VernierAsymptoticV1
open VernierZetaV1 VernierErrorV1 Filter
open scoped Topology
noncomputable section

theorem error_le_reciprocal (N : ℕ) (hN : 2≤N) : relativeError N ≤ (N:ℝ)⁻¹ := by
  have h := (relative_error_bounds N hN).2
  have hn := shell_gt_one N hN
  have hn2 : (2:ℝ)≤N := by exact_mod_cast hN
  have hd : 0<3*((N:ℝ)^2-1) := by nlinarith
  apply le_trans h
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ hd (by linarith)).mpr
  nlinarith

theorem reciprocal_tendsto_zero :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

theorem error_tendsto_zero : Tendsto relativeError atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop 2] with N hN
    exact (relative_error_bounds N hN).1
  · filter_upwards [eventually_ge_atTop 2] with N hN
    exact error_le_reciprocal N hN
  · exact reciprocal_tendsto_zero

theorem ratio_error_identity (N : ℕ) (hN : 2≤N) :
    zeta N/(N:ℝ)⁻¹ = 1+relativeError N := by
  have hn := shell_gt_one N hN
  have hn0 : (N:ℝ) ≠ 0 := by linarith
  unfold relativeError
  field_simp
  ring

theorem shell_relative_asymptotic :
    Tendsto (fun N : ℕ => zeta N/(N:ℝ)⁻¹) atTop (𝓝 1) := by
  have he : (fun N : ℕ => zeta N/(N:ℝ)⁻¹) =ᶠ[atTop] (fun N => 1+relativeError N) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact ratio_error_identity N hN
  apply Tendsto.congr' he.symm
  simpa using tendsto_const_nhds.add error_tendsto_zero

theorem factorial_tendsto_atTop : Tendsto Nat.factorial atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with k hk
  exact hk.trans (Nat.self_le_factorial k)

theorem factorial_error_tendsto_zero :
    Tendsto (fun k : ℕ => relativeError (Nat.factorial k)) atTop (𝓝 0) :=
  error_tendsto_zero.comp factorial_tendsto_atTop

theorem factorial_relative_asymptotic :
    Tendsto (fun k : ℕ => zeta (Nat.factorial k)/((Nat.factorial k:ℕ):ℝ)⁻¹) atTop (𝓝 1) :=
  shell_relative_asymptotic.comp factorial_tendsto_atTop

end
end FVLT.VernierAsymptoticV1
