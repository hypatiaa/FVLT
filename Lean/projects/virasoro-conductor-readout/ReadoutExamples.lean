import ConductorReadout
import VacuumOperators

/-! A shell-720 readout of explicit ambient oscillator moves. -/

namespace FVLT.VirasoroReadout

open MvPolynomial VacuumOperators
noncomputable section

/-- Take the same FVLT readout on a rational polynomial oscillator output. -/
def oscillatorReadout (f : VacuumOperators.Fock) : FockCheck.Poly (ZMod 720) :=
  periodizedReadout (MvPolynomial.map (Rat.castHom ℂ) f)

theorem oscillatorReadout_smul (c : ℚ) (f : VacuumOperators.Fock) :
    oscillatorReadout (c • f) = (c : ℂ) • oscillatorReadout f := by
  unfold oscillatorReadout
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C,
    MvPolynomial.C_mul', map_smul, Rat.coe_castHom]

theorem oscillatorReadout_X (k : ℕ) :
    oscillatorReadout (X k) = if k.Coprime 720 then X (k : ZMod 720) else 0 := by
  rw [oscillatorReadout, MvPolynomial.map_X, periodizedReadout_mode]

/-- The two first-mode shifts both take bin 7 out of the top conductor.
Reading only after the commutator retains the nonzero return. -/
theorem seven_leaves_and_returns (cutoff : ℕ) (hcut : 7 < cutoff) :
    let A := positiveMode cutoff 1 (fun _ => True)
    let B := negativeMode cutoff 1 (fun _ => True)
    oscillatorReadout (A (X 7)) = 0 ∧
      oscillatorReadout (B (X 7)) = 0 ∧
      oscillatorReadout (A (B (X 7)) - B (A (X 7))) =
        (14 : ℂ) • X (7 : ZMod 720) := by
  let A := positiveMode cutoff 1 (fun _ => True)
  let B := negativeMode cutoff 1 (fun _ => True)
  change oscillatorReadout (A (X 7)) = 0 ∧
    oscillatorReadout (B (X 7)) = 0 ∧
    oscillatorReadout (A (B (X 7)) - B (A (X 7))) = (14 : ℂ) • X (7 : ZMod 720)
  have hD7 : A (X 7) = (7 : ℚ) • X 6 :=
    positiveMode_one_X_succ (cutoff := cutoff) (j := 6) (by decide) (by omega)
  have hD8 : A (X 8) = (8 : ℚ) • X 7 :=
    positiveMode_one_X_succ (cutoff := cutoff) (j := 7) (by decide) hcut
  have hU6 : B (X 6) = (6 : ℚ) • X 7 :=
    negativeMode_one_X (cutoff := cutoff) (j := 6) (by decide) (by omega)
  have hU7 : B (X 7) = (7 : ℚ) • X 8 :=
    negativeMode_one_X (cutoff := cutoff) (j := 7) (by decide) hcut
  have hbr : A (B (X 7)) - B (A (X 7)) = (14 : ℚ) • X 7 := by
    rw [hU7, hD7, map_smul, map_smul, hD8, hU6, smul_smul, smul_smul, ← sub_smul]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hD7, oscillatorReadout_smul, oscillatorReadout_X]
    simp [show ¬Nat.Coprime 6 720 by decide]
  · rw [hU7, oscillatorReadout_smul, oscillatorReadout_X]
    simp [show ¬Nat.Coprime 8 720 by decide]
  · rw [hbr, oscillatorReadout_smul, oscillatorReadout_X]
    norm_num [show Nat.Coprime 7 720 by decide]

end
end FVLT.VirasoroReadout
