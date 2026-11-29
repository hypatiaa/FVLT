import ConductorArithmetic

noncomputable section
namespace Ratioque.ConductorBridge
open Finset RHConnections

/-- Assemble the shell energy from its common coefficient and its multiplicity. -/
theorem assemble_spectrum (B X L q : ℕ) (hL : 0 < L) (hq : q ∣ L)
    (fourier : ∀ k₁ k₂ : ℕ, dft2 L (mertensComb B X L) k₁ k₂ =
      (L:ℂ) * ∑ a ∈ (Icc 1 X).filter (fun a => Nat.Coprime a B ∧ ord2 L k₁ k₂ ∣ a),
        ((RHConnections.ArithmeticFourierInversion.M (X/a) : ℝ):ℂ) / a)
    (multiplicity : (∑ k₁ ∈ range L, ∑ k₂ ∈ range L,
      if ord2 L k₁ k₂ = q then (1:ℝ) else 0) =
      (q:ℝ)^2 * CoherentEnergyBounds.j q) :
    Efull2 L q (mertensComb B X L) =
      if q ≤ X ∧ Nat.Coprime q B then
        CoherentEnergyBounds.j q * (ArithmeticFourierInversion.S B (X / q)) ^ 2
      else 0 := by
  classical
  have hqpos := Nat.pos_of_dvd_of_pos hq hL
  have hlr : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hqr : (q:ℝ) ≠ 0 := by exact_mod_cast hqpos.ne'
  let A : ℝ := (L:ℝ) * channel B X q
  have term (i k : ℕ) : (if ord2 L i k = q then ‖dft2 L (mertensComb B X L) i k‖^2 else 0)
      = (if ord2 L i k = q then (1:ℝ) else 0) * A^2 := by
    by_cases h : ord2 L i k = q
    · simp only [h, ite_true, one_mul]
      rw [fourier, h]
      have eqc : (L:ℂ) * (∑ a ∈ (Icc 1 X).filter (fun a => Nat.Coprime a B ∧ q ∣ a),
          ((ArithmeticFourierInversion.M (X/a):ℝ):ℂ) / a) = (A:ℂ) := by
        unfold A channel
        push_cast
        rfl
      rw [eqc, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · simp [h]
  unfold Efull2
  simp_rw [term, ← sum_mul]
  rw [multiplicity, show A = (L:ℝ) * channel B X q from rfl, channel_eq B X q hqpos]
  split_ifs <;> field_simp
  ring

end Ratioque.ConductorBridge
end
