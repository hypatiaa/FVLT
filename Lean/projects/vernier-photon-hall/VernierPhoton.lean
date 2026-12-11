import QuantumInfo.States.Pure.Braket
import QuantumInfo.States.Pure.Qubit
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

/-! Robin Miller’s FVLT Vernier in PhysLib’s two-mode, one-photon sector. -/

namespace FVLT.VernierPhoton

noncomputable section
set_option autoImplicit false

/-- The first mode is occupied in basis state 0, the second in basis state 1. -/
def occupation (i : Qubit) : ℕ × ℕ := if i = 0 then (1, 0) else (0, 1)

theorem one_photon_per_basis_state (i : Qubit) :
    (occupation i).1 + (occupation i).2 = 1 := by
  unfold occupation
  split <;> decide

private def flank (carrier : ℝ) (q tooth : ℕ) (s : ℝ) (i : Qubit) : ℂ :=
  Complex.exp (↑(Real.pi * s *
    (carrier + if i = 0 then -((tooth : ℝ) / q) else (tooth : ℝ) / q)) * Complex.I) /
    (Real.sqrt 2 : ℂ)

/-- Equal-weight coherent superposition of the two single-occupation modes. -/
def vernierKet (carrier : ℝ) (q tooth : ℕ) (s : ℝ) : Ket Qubit where
  vec := flank carrier q tooth s
  normalized' := by
    have h (i : Qubit) : ‖flank carrier q tooth s i‖ ^ 2 = (1 : ℝ) / 2 := by
      rw [flank, norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), div_pow, one_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Fin.sum_univ_two, h, h]
    norm_num

private theorem sqrt_two_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'

theorem vernierKet_amplitude_ne_zero (carrier s : ℝ) (q tooth : ℕ) (i : Qubit) :
    (vernierKet carrier q tooth s).vec i ≠ 0 := by
  change flank carrier q tooth s i ≠ 0
  unfold flank
  exact div_ne_zero (Complex.exp_ne_zero _) sqrt_two_ne_zero

/-- Ratio chart of the two-mode pure state when the first amplitude is nonzero. -/
def relativePhase (ψ : Ket Qubit) : ℂ := ψ.vec 1 / ψ.vec 0

private abbrev fullTurn : ℂ := 2 * (Real.pi : ℂ) * Complex.I

/-- The carrier-free Vernier phase, in the kernel's πi convention. -/
def beat (q tooth : ℕ) (s : ℝ) : ℂ :=
  Complex.exp (fullTurn * ↑(s * (tooth : ℝ) / (q : ℝ)))

theorem relativePhase_vernierKet (carrier : ℝ) (q tooth : ℕ) (s : ℝ) :
    relativePhase (vernierKet carrier q tooth s) = beat q tooth s := by
  simp only [relativePhase, vernierKet, flank, ite_eq_right (by decide : (1 : Qubit) ≠ 0)]
  rw [div_div_div_cancel_right₀ sqrt_two_ne_zero, ← Complex.exp_sub]
  unfold beat
  congr 1
  push_cast
  ring

private theorem beat_add (q tooth : ℕ) (s t : ℝ) :
    beat q tooth (s + t) = beat q tooth s * beat q tooth t := by
  unfold beat
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem beat_nat_eq_one_iff {q : ℕ} (hq : 0 < q) (tooth n : ℕ) :
    beat q tooth n = 1 ↔ q ∣ n * tooth := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hturn : fullTurn ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  unfold beat
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨z, hz⟩
    have hz' : (↑((n : ℝ) * (tooth : ℝ) / (q : ℝ)) : ℂ) = (z : ℂ) :=
      mul_left_cancel₀ hturn (by simpa only [mul_comm (z : ℂ) fullTurn] using hz)
    have hzR : (n : ℝ) * (tooth : ℝ) / (q : ℝ) = (z : ℝ) := by
      exact_mod_cast hz'
    have hprod : (n : ℝ) * (tooth : ℝ) = (q : ℝ) * z := by
      simpa only [mul_comm (z : ℝ)] using (div_eq_iff hq').mp hzR
    have hprodZ : ((n * tooth : ℕ) : ℤ) = (q : ℤ) * z := by exact_mod_cast hprod
    exact_mod_cast (show (q : ℤ) ∣ ((n * tooth : ℕ) : ℤ) from ⟨z, hprodZ⟩)
  · rintro ⟨m, hm⟩
    have hr : (n : ℝ) * (tooth : ℝ) / (q : ℝ) = (m : ℝ) := by
      apply (div_eq_iff hq').mpr
      exact_mod_cast hm.trans (mul_comm q m)
    refine ⟨m, ?_⟩
    rw [hr]
    push_cast
    exact mul_comm _ _

/-- Returning across n integer steps is equivalent to q dividing n times the tooth. -/
theorem relativePhase_shift_iff (carrier s : ℝ) {q : ℕ} (hq : 0 < q) (tooth n : ℕ) :
    relativePhase (vernierKet carrier q tooth (s + n)) =
      relativePhase (vernierKet carrier q tooth s) ↔ q ∣ n * tooth := by
  rw [relativePhase_vernierKet, relativePhase_vernierKet, beat_add, ← beat_nat_eq_one_iff hq]
  have hne : beat q tooth s ≠ 0 := Complex.exp_ne_zero _
  constructor
  · intro h
    exact mul_left_cancel₀ hne (h.trans (mul_one _).symm)
  · intro h
    rw [h, mul_one]

theorem tooth_one_returns_iff (carrier s : ℝ) (n : ℕ) :
    relativePhase (vernierKet carrier 35 1 (s + n)) =
      relativePhase (vernierKet carrier 35 1 s) ↔ 35 ∣ n := by
  simpa only [mul_one] using relativePhase_shift_iff carrier s (by decide : 0 < (35 : ℕ)) 1 n

theorem tooth_five_returns_iff (carrier s : ℝ) (n : ℕ) :
    relativePhase (vernierKet carrier 35 5 (s + n)) =
      relativePhase (vernierKet carrier 35 5 s) ↔ 7 ∣ n := by
  rw [relativePhase_shift_iff carrier s (by decide : 0 < (35 : ℕ))]
  change 7 * 5 ∣ n * 5 ↔ 7 ∣ n
  exact mul_dvd_mul_iff_right (by decide : (5 : ℕ) ≠ 0)

theorem tooth_one_first_return (carrier s : ℝ) :
    IsLeast {n : ℕ | 0 < n ∧ relativePhase (vernierKet carrier 35 1 (s + n)) =
      relativePhase (vernierKet carrier 35 1 s)} 35 := by
  refine ⟨⟨by decide, (tooth_one_returns_iff carrier s 35).2 dvd_rfl⟩, ?_⟩
  intro n hn
  exact Nat.le_of_dvd hn.1 ((tooth_one_returns_iff carrier s n).1 hn.2)

theorem tooth_five_first_return (carrier s : ℝ) :
    IsLeast {n : ℕ | 0 < n ∧ relativePhase (vernierKet carrier 35 5 (s + n)) =
      relativePhase (vernierKet carrier 35 5 s)} 7 := by
  refine ⟨⟨by decide, (tooth_five_returns_iff carrier s 7).2 dvd_rfl⟩, ?_⟩
  intro n hn
  exact Nat.le_of_dvd hn.1 ((tooth_five_returns_iff carrier s n).1 hn.2)

#print axioms one_photon_per_basis_state
#print axioms vernierKet_amplitude_ne_zero
#print axioms relativePhase_vernierKet
#print axioms relativePhase_shift_iff
#print axioms tooth_one_first_return
#print axioms tooth_five_first_return

end
end FVLT.VernierPhoton
