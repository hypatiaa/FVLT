import GearboxGauss720
import Mathlib.Tactic

noncomputable section

namespace Ratioque.GearboxGauss

abbrev Mat720 := Matrix (Fin 720) (Fin 720) ℂ

private theorem tau_ne : tau 720 ≠ 0 := by
  simp [tau, Complex.exp_ne_zero]

private theorem tau_period : tau 720 ^ (1440 : ℕ) = 1 := by
  have hp : IsPrimitiveRoot (omega 720) 720 := Complex.isPrimitiveRoot_exp 720 (by decide)
  rw [show (1440 : ℕ) = 2 * 720 by decide, pow_mul, tau_sq 720 (by decide), hp.pow_eq_one]

private def phase (t : ℤ) : ℂ := tau 720 ^ t

private theorem phase_add (s t : ℤ) : phase (s + t) = phase s * phase t :=
  zpow_add₀ tau_ne s t

private theorem phase_period (q : ℤ) : phase (1440 * q) = 1 := by
  unfold phase
  rw [zpow_mul, show tau 720 ^ (1440 : ℤ) = 1 by exact tau_period, one_zpow]

private theorem phase_shift (t q : ℤ) : phase (t + 1440 * q) = phase t := by
  rw [phase_add, phase_period, mul_one]

/-- The representative of an integer on the 720-point wheel. -/
def residue720 (a : ℤ) : Fin 720 :=
  ⟨(a % 720).toNat, by
    have h₁ := Int.emod_nonneg a (by decide : (720 : ℤ) ≠ 0)
    have h₂ := Int.emod_lt_of_pos a (by decide : (0 : ℤ) < 720)
    omega⟩

private theorem translation (j : Fin 720) (a : ℤ) :
    ∃ q : ℤ, ((j + residue720 a).val : ℤ) = j.val + a + 720 * q := by
  have ha : ((residue720 a).val : ℤ) = a % 720 := by
    unfold residue720
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hd : a % 720 + 720 * (a / 720) = a := by omega
  rw [Fin.val_add_eq_ite]
  split_ifs with h
  · exact ⟨-(a / 720)-1, by omega⟩
  · exact ⟨-(a / 720), by omega⟩

/-- The Weyl matrix τ^(ab) X^a Z^b, with integer labels and cyclic shifts. -/
def Weyl720 (a b : ℤ) : Mat720 :=
  fun j k => if j = k + residue720 a then phase (a*b + 2*(k.val : ℤ)*b) else 0

private def scale720 : ℂ := (↑(Real.sqrt 720) : ℂ)⁻¹

private def lifted (j k : ℤ) : ℂ := scale720 * phase (2*j*k+k^2)

private theorem entry (j k : Fin 720) : U720 j k = lifted j.val k.val := by
  rw [show U720 j k = scale720 * (omega 720 ^ (j.val*k.val) * tau 720 ^ (k.val^2)) by
    simp [U720, scale720, D, F, Matrix.mul_diagonal, mul_assoc]]
  unfold lifted
  congr 1
  rw [phase_add, ← tau_sq 720 (by decide), ← pow_mul]
  have h₁ : (2*(j.val : ℤ)*k.val) = ((2*(j.val*k.val) : ℕ) : ℤ) := by
    push_cast
    ring
  have h₂ : ((k.val : ℤ)^2) = ((k.val^2 : ℕ) : ℤ) := by simp only [Nat.cast_pow]
  rw [h₁, h₂]
  exact (congrArg₂ (· * ·) (zpow_natCast (tau 720) _) (zpow_natCast (tau 720) _)).symm

private theorem lifted_row (j k q : ℤ) : lifted (j + 720*q) k = lifted j k := by
  unfold lifted
  rw [show 2*(j+720*q)*k+k^2 = (2*j*k+k^2)+1440*(q*k) by ring, phase_shift]

private theorem lifted_col (j k q : ℤ) : lifted j (k + 720*q) = lifted j k := by
  unfold lifted
  rw [show 2*j*(k+720*q)+(k+720*q)^2 =
      (2*j*k+k^2)+1440*(j*q+k*q+360*q^2) by ring, phase_shift]

/-- Positive Fourier/chirp covariance for all integer Weyl labels. -/
theorem gearbox720_weyl_intertwine (a b : ℤ) :
    U720 * Weyl720 a b = Weyl720 (-a-b) a * U720 := by
  ext j k
  have hleft : (U720 * Weyl720 a b) j k =
      U720 j (k + residue720 a) * phase (a*b+2*(k.val : ℤ)*b) := by
    classical
    simp [Matrix.mul_apply, Weyl720, mul_ite, Finset.sum_ite_eq']
  let c := -a-b
  let l := j - residue720 c
  have hl (i : Fin 720) : j = i + residue720 c ↔ i = l := by
    dsimp [l]
    constructor
    · intro h
      rw [h, add_sub_cancel_right]
    · intro h
      rw [h, sub_add_cancel]
  have hright : (Weyl720 c a * U720) j k =
      phase (c*a+2*(l.val : ℤ)*a) * U720 l k := by
    classical
    simp [Matrix.mul_apply, Weyl720, hl, ite_mul, Finset.sum_ite_eq']
  change (U720 * Weyl720 a b) j k = (Weyl720 c a * U720) j k
  rw [hleft, hright, entry, entry]
  obtain ⟨q,hq⟩ := translation k a
  obtain ⟨r,hr⟩ := translation l c
  rw [show l + residue720 c = j by exact (sub_add_cancel j _)] at hr
  have hlift : (l.val : ℤ) = j.val - c + 720 * (-r) := by linarith
  rw [hq, lifted_col, hlift, lifted_row]
  have hphase : phase (c*a+2*((j.val : ℤ)-c+720 * (-r))*a) =
      phase (c*a+2*((j.val : ℤ)-c)*a) := by
    rw [show c*a+2*((j.val : ℤ)-c+720*(-r))*a =
      c*a+2*((j.val : ℤ)-c)*a + 1440*((-r)*a) by ring, phase_shift]
  rw [hphase]
  unfold lifted
  calc
    _ = scale720 * phase (2*(j.val : ℤ)*(k.val+a)+(k.val+a)^2 + (a*b+2*(k.val : ℤ)*b)) := by
      rw [phase_add (2*(j.val : ℤ)*(k.val+a)+(k.val+a)^2), mul_assoc]
    _ = scale720 * phase (c*a+2*((j.val : ℤ)-c)*a + (2*((j.val : ℤ)-c)*k.val+k.val^2)) := by
      apply congrArg (fun t : ℤ => scale720 * phase t)
      dsimp only [c]
      ring
    _ = _ := by rw [phase_add (c*a+2*((j.val : ℤ)-c)*a)]; ring

/-- The inverse obtained from the checked scalar cube. -/
def Uinv720 : Mat720 := (tau 720 ^ (180 : ℕ))⁻¹ • U720 ^ 2

theorem U720_mul_Uinv720 : U720 * Uinv720 = 1 := by
  rw [Uinv720, Matrix.mul_smul, ← pow_succ', gearbox720_cube, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ tau_ne), one_smul]

theorem Uinv720_mul_U720 : Uinv720 * U720 = 1 := by
  rw [Uinv720, smul_mul_assoc, ← pow_succ, gearbox720_cube, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ tau_ne), one_smul]

theorem gearbox720_weyl_covariance (a b : ℤ) :
    U720 * Weyl720 a b * Uinv720 = Weyl720 (-a-b) a := by
  rw [gearbox720_weyl_intertwine, mul_assoc, U720_mul_Uinv720, mul_one]

#print axioms gearbox720_weyl_intertwine
#print axioms gearbox720_weyl_covariance

end Ratioque.GearboxGauss
