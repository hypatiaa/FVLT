import VirasoroPolynomial

noncomputable section
namespace FVLT.VacuumOperators

/-- Inserting any rational idempotent between stabilized ambient modes
adds the two signed contributions through its complement. -/
theorem compressed_polynomial_bracket (P : Module.End ℚ Fock) (hP : P * P = P) (m n : ℤ) :
    (P * mode m * P) * (P * mode n * P) - (P * mode n * P) * (P * mode m * P) =
      ((m : ℚ) - n) • (P * mode (m+n) * P) +
      (if m+n = 0 then ((m : ℚ)^3-m)/12 else 0) • P -
      P * mode m * (1-P) * mode n * P + P * mode n * (1-P) * mode m * P := by
  have h : mode m * mode n - mode n * mode m =
      ((m : ℚ) - n) • mode (m+n) +
      (if m+n = 0 then ((m : ℚ)^3-m)/12 else 0) • (1 : Module.End ℚ Fock) := by
    apply LinearMap.ext
    intro v
    exact polynomial_virasoro_bracket m n v
  rw [FVLT.VirasoroReadout.compression_bracket P _ _ hP, h]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, hP]

end FVLT.VacuumOperators
