import FVLTPhaseAddressV1
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Integer-rosette N3, its doubled phase clock, and explicit unit normalization. -/
namespace FVLT.InstrumentClockV1
open CoupledPointV1 PhaseAddressV1
noncomputable section

def clock (m : Modulus) : ℕ := 2*m.n3

theorem clock_pos (m : Modulus) : 0<clock m := Nat.mul_pos (by decide) m.positive
instance (m : Modulus) : NeZero (clock m) := ⟨Nat.ne_of_gt (clock_pos m)⟩

def normalizedPoint (m : Modulus) (k s : ℤ) : ℂ :=
  CoupledPointV1.point m k s / (m.n3:ℂ)

theorem n3_complex_ne_zero (m : Modulus) : (m.n3:ℂ) ≠ 0 := by
  exact_mod_cast Nat.ne_of_gt m.positive

theorem normalized_eq_phasor (m : Modulus) (k s : ℤ) :
    normalizedPoint m k s = phasor (address m k s : ℝ) := by
  rw [normalizedPoint,coupled_point_eq]
  field_simp [n3_complex_ne_zero m]

theorem normalized_norm (m : Modulus) (k s : ℤ) : ‖normalizedPoint m k s‖=1 := by
  rw [normalized_eq_phasor,norm_phasor]

theorem normalized_eq_character (m : Modulus) (k s : ℤ) :
    normalizedPoint m k s = ZMod.stdAddChar ((k : ZMod (clock m))*(s : ZMod (clock m))) := by
  rw [normalized_eq_phasor,← Int.cast_mul,ZMod.stdAddChar_coe]
  unfold phasor address clock
  push_cast
  congr 1
  field_simp [n3_complex_ne_zero m]

theorem clock_period (m : Modulus) (k s : ℤ) :
    normalizedPoint m k (s+(clock m:ℤ)) = normalizedPoint m k s := by
  simp only [normalized_eq_character,Int.cast_add,Int.cast_natCast,ZMod.natCast_self,add_zero]

theorem half_clock_sign (m : Modulus) (k : ℤ) :
    normalizedPoint m k (m.n3:ℤ) = (-1:ℂ)^k := by
  rw [normalized_eq_phasor]
  have ha : (address m k (m.n3:ℤ) : ℝ) = (k:ℝ) := by
    unfold address
    push_cast
    field_simp [n3_real_ne_zero m]
  rw [ha,phasor_int]

theorem odd_clock_witness (m : Modulus) : normalizedPoint m 1 (m.n3:ℤ) = -1 := by
  rw [half_clock_sign]
  simp

theorem selected_clock (n1 : ℕ) (i : RosetteTrailV1.Trail n1) :
    clock (RosetteTrailV1.modulus n1 i) = 2*(Nat.factorial n1+1-i.val) := rfl

def normalizedRadial (m : Modulus) (alpha n6 : ℝ) (k s : ℤ) : ℂ :=
  AlphaAmplitudeV1.point m alpha n6 k s / (AlphaAmplitudeV1.radius m alpha n6:ℂ)

theorem normalized_radial_eq (m : Modulus) (alpha n6 : ℝ) (hn6 : n6≠0) (k s : ℤ) :
    normalizedRadial m alpha n6 k s = normalizedPoint m k s := by
  have hr : AlphaAmplitudeV1.radius m alpha n6 ≠ 0 :=
    (AlphaAmplitudeV1.radius_ne_zero_iff m alpha n6).mpr hn6
  have hc : (AlphaAmplitudeV1.radius m alpha n6:ℂ) ≠ 0 := by exact_mod_cast hr
  unfold normalizedRadial
  rw [alpha_point_eq,normalized_eq_phasor]
  field_simp [hc]

theorem normalized_radial_zero (m : Modulus) (alpha : ℝ) (k s : ℤ) :
    normalizedRadial m alpha 0 k s = 0 := by
  simp [normalizedRadial,AlphaAmplitudeV1.point,AlphaAmplitudeV1.radius]

end
end FVLT.InstrumentClockV1
