import GearboxGauss
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.EquivFin

noncomputable section

namespace Ratioque.GearboxGauss

open Complex
open scoped BigOperators

private abbrev t : ℂ := tau 720

private theorem t_pow (k : ℕ) :
    t ^ k = Complex.exp (((k : ℂ) * (Real.pi : ℂ) / 720) * I) := by
  have h : 720 % 2 ≠ 1 := by decide
  change tau 720 ^ k = _
  rw [tau, ite_eq_right h, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

private theorem t_half : t ^ 720 = -1 := by
  rw [t_pow, show (↑(720 : ℕ) : ℂ) * ↑Real.pi / 720 = ↑Real.pi by push_cast; ring, Complex.exp_pi_mul_I]

private theorem t_period : t ^ 1440 = 1 := by
  rw [show (1440 : ℕ) = 720 * 2 by decide, pow_mul, t_half]
  norm_num

private theorem t_reduce (a q r : ℕ) (h : a = 1440 * q + r) : t ^ a = t ^ r := by
  rw [h, pow_add, pow_mul, t_period, one_pow, one_mul]

private theorem t_shift (a q : ℕ) : t ^ ((a + 720 * q) ^ 2) = t ^ (a ^ 2) := by
  apply t_reduce _ (a * q + 360 * q ^ 2)
  ring

private def raw (ijk : Fin 16 × Fin 9 × Fin 5) : ℕ :=
  45 * ijk.1.val + 80 * ijk.2.1.val + 144 * ijk.2.2.val

private def index720 (ijk : Fin 16 × Fin 9 × Fin 5) : Fin 720 :=
  ⟨raw ijk % 720, Nat.mod_lt _ (by decide)⟩

private theorem index720_injective : Function.Injective index720 := by
  rintro ⟨i,j,k⟩ ⟨a,b,c⟩ h
  have hh := congrArg Fin.val h
  change (45*i.val + 80*j.val + 144*k.val) % 720 =
    (45*a.val + 80*b.val + 144*c.val) % 720 at hh
  have hi := congrArg (fun s : ℕ => (5 * (s % 16)) % 16) hh
  have hj := congrArg (fun s : ℕ => (8 * (s % 9)) % 9) hh
  have hk := congrArg (fun s : ℕ => (4 * (s % 5)) % 5) hh
  simp only [Nat.mod_mod_of_dvd _ (show 16 ∣ 720 by decide)] at hi
  simp only [Nat.mod_mod_of_dvd _ (show 9 ∣ 720 by decide)] at hj
  simp only [Nat.mod_mod_of_dvd _ (show 5 ∣ 720 by decide)] at hk
  have hia : i = a := Fin.ext (by have := i.isLt; have := a.isLt; omega)
  have hjb : j = b := Fin.ext (by have := j.isLt; have := b.isLt; omega)
  have hkc : k = c := Fin.ext (by have := k.isLt; have := c.isLt; omega)
  simp [hia, hjb, hkc]

private def coords720 : Fin 16 × Fin 9 × Fin 5 ≃ Fin 720 :=
  Equiv.ofBijective index720
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨index720_injective, by norm_num⟩)

private theorem factor_term (p : Fin 16 × Fin 9 × Fin 5) :
    t ^ ((coords720 p).val ^ 2) =
      t ^ ((45 * p.1.val) ^ 2) *
      (t ^ ((80 * p.2.1.val) ^ 2) * t ^ ((144 * p.2.2.val) ^ 2)) := by
  change t ^ ((raw p % 720) ^ 2) = _
  rw [← t_shift (raw p % 720) (raw p / 720), Nat.mod_add_div]
  have h : raw p ^ 2 = (45 * p.1.val) ^ 2 + ((80 * p.2.1.val) ^ 2 +
      (144 * p.2.2.val) ^ 2) + 1440 *
        (5 * p.1.val * p.2.1.val + 9 * p.1.val * p.2.2.val + 16 * p.2.1.val * p.2.2.val) := by
    unfold raw
    ring
  rw [h, pow_add, pow_mul, t_period, one_pow, mul_one, pow_add, pow_add]

private theorem factor_sum : G 720 =
    (∑ i : Fin 16, t ^ ((45 * i.val) ^ 2)) *
    ((∑ j : Fin 9, t ^ ((80 * j.val) ^ 2)) * (∑ k : Fin 5, t ^ ((144 * k.val) ^ 2))) := by
  unfold G
  rw [← Equiv.sum_comp coords720]
  simp_rw [factor_term]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

private theorem t_antipode (j : ℕ) : t ^ (j + 720) = -(t ^ j) := by
  rw [pow_add, t_half, mul_neg_one]

private theorem local16 : (∑ i : Fin 16, t ^ ((45 * i.val) ^ 2)) = -4 * t ^ 180 := by
  norm_num [Fin.sum_univ_succ, Fin.val_succ]
  rw [t_reduce 2025 1 585 (by decide)]
  rw [t_reduce 8100 5 900 (by decide)]
  rw [t_reduce 18225 12 945 (by decide)]
  rw [t_reduce 32400 22 720 (by decide)]
  rw [t_reduce 50625 35 225 (by decide)]
  rw [t_reduce 72900 50 900 (by decide)]
  rw [t_reduce 99225 68 1305 (by decide)]
  rw [t_reduce 129600 90 0 (by decide)]
  rw [t_reduce 164025 113 1305 (by decide)]
  rw [t_reduce 202500 140 900 (by decide)]
  rw [t_reduce 245025 170 225 (by decide)]
  rw [t_reduce 291600 202 720 (by decide)]
  rw [t_reduce 342225 237 945 (by decide)]
  rw [t_reduce 396900 275 900 (by decide)]
  rw [t_reduce 455625 316 585 (by decide)]
  rw [show t ^ 720 = -1 from t_half,
    show t ^ 900 = -(t ^ 180) from t_antipode 180,
    show t ^ 945 = -(t ^ 225) from t_antipode 225,
    show t ^ 1305 = -(t ^ 585) from t_antipode 585]
  norm_num
  ring

private theorem t_ninth :
    1 + t ^ 480 + (t ^ 480) ^ 2 = 0 := by
  let w := t ^ 480
  have hp : IsPrimitiveRoot t 1440 := by
    have h : 720 % 2 ≠ 1 := by decide
    change IsPrimitiveRoot (tau 720) 1440
    rw [tau, ite_eq_right h, show (Real.pi : ℂ) * I / ↑(720 : ℕ) = 2 * ↑Real.pi * I / 1440 by push_cast; ring]
    exact Complex.isPrimitiveRoot_exp 1440 (by decide)
  have hw : w ≠ 1 := by
    intro e
    have h01 : t ^ 480 = t ^ 0 := by simpa [w] using e
    have he := hp.pow_inj (show 480 < 1440 by decide) (show 0 < 1440 by decide) h01
    omega
  have hw3 : w ^ 3 = 1 := by
    change (t ^ 480) ^ 3 = 1
    rw [← pow_mul, show (480 : ℕ) * 3 = 1440 by decide, t_period]
  have h : (1 + w + w^2) * (w-1) = 0 := by linear_combination hw3
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hw)

private theorem local_five_value : 1 + 2 * t ^ 576 + 2 * t ^ 864 =
    -(↑(Real.sqrt 5) : ℂ) := by
  rw [t_pow, t_pow]
  have h576 : (↑(576 : ℕ) : ℂ) * ↑Real.pi / 720 =
      (Real.pi : ℂ) - ((Real.pi / 5 : ℝ) : ℂ) := by push_cast; ring
  have h864 : (↑(864 : ℕ) : ℂ) * ↑Real.pi / 720 =
      (Real.pi : ℂ) + ((Real.pi / 5 : ℝ) : ℂ) := by push_cast; ring
  rw [h576, h864, sub_mul, add_mul, sub_eq_add_neg, Complex.exp_add, Complex.exp_add,
    Complex.exp_pi_mul_I, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg, ← Complex.ofReal_cos, Real.cos_pi_div_five]
  push_cast
  ring

private theorem t_eighth : t ^ 180 = (↑(Real.sqrt 2) : ℂ) / 2 * (1 + I) := by
  rw [t_pow, show (↑(180 : ℕ) : ℂ) * ↑Real.pi / 720 = ((Real.pi / 4 : ℝ) : ℂ) by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  ring

private theorem local9 : (∑ i : Fin 9, t ^ ((80 * i.val) ^ 2)) = 3 := by
  norm_num [Fin.sum_univ_succ, Fin.val_succ]
  rw [t_reduce 6400 4 640 (by decide)]
  rw [t_reduce 25600 17 1120 (by decide)]
  rw [t_reduce 57600 40 0 (by decide)]
  rw [t_reduce 102400 71 160 (by decide)]
  rw [t_reduce 160000 111 160 (by decide)]
  rw [t_reduce 230400 160 0 (by decide)]
  rw [t_reduce 313600 217 1120 (by decide)]
  rw [t_reduce 409600 284 640 (by decide)]
  rw [show t ^ 640 = t ^ 160 * t ^ 480 by rw [← pow_add],
    show t ^ 1120 = t ^ 160 * (t ^ 480)^2 by rw [← pow_mul, ← pow_add]]
  norm_num
  linear_combination (2 * t ^ 160) * t_ninth

private theorem local5 : (∑ i : Fin 5, t ^ ((144 * i.val) ^ 2)) = -(↑(Real.sqrt 5) : ℂ) := by
  norm_num [Fin.sum_univ_succ, Fin.val_succ]
  rw [t_reduce 20736 14 576 (by decide)]
  rw [t_reduce 82944 57 864 (by decide)]
  rw [t_reduce 186624 129 864 (by decide)]
  rw [t_reduce 331776 230 576 (by decide)]
  calc
    _ = 1 + 2 * t ^ 576 + 2 * t ^ 864 := by ring
    _ = _ := local_five_value

/-- The 720-tooth gearbox Gauss sum, using the original positive phase convention. -/
theorem gauss720 : G 720 = 6 * (1 + I) * (↑(Real.sqrt 10) : ℂ) := by
  rw [factor_sum, local16, local9, local5, t_eighth]
  have hs : Real.sqrt 2 * Real.sqrt 5 = Real.sqrt 10 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hs' : (↑(Real.sqrt 2) : ℂ) * ↑(Real.sqrt 5) = ↑(Real.sqrt 10) := by exact_mod_cast hs
  calc
    _ = 6 * (1 + I) * ((↑(Real.sqrt 2) : ℂ) * ↑(Real.sqrt 5)) := by ring
    _ = _ := by rw [hs']

/-- The normalized positive-Fourier gearbox on `Fin 720`. -/
def U720 : Matrix (Fin 720) (Fin 720) ℂ :=
  ((↑(Real.sqrt 720) : ℂ)⁻¹ • F 720) * D 720

private theorem gauss720_as_phase : G 720 = (↑(Real.sqrt 720) : ℂ) * t ^ 180 := by
  have hs : Real.sqrt 720 = 12 * Real.sqrt 5 := by
    calc
      _ = Real.sqrt ((12 : ℝ) ^ 2 * 5) := by norm_num
      _ = (12 : ℝ) * Real.sqrt 5 := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  rw [factor_sum, local16, local9, local5, hs]
  push_cast
  ring

/-- The normalized cube is the scalar eighth-root phase. -/
theorem gearbox720_cube :
    U720 ^ 3 = (tau 720 ^ 180) • (1 : Matrix (Fin 720) (Fin 720) ℂ) := by
  let s : ℂ := ↑(Real.sqrt 720)
  have hpos : 0 < Real.sqrt 720 := Real.sqrt_pos.2 (by norm_num)
  have hs : s ≠ 0 := by
    dsimp [s]
    exact_mod_cast hpos.ne'
  have hs2 : s ^ 2 = 720 := by
    dsimp [s]
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 720 by norm_num)
  rw [U720, smul_mul_assoc, smul_pow, gearbox_cube 720 (by decide), smul_smul]
  change (s⁻¹ ^ 3 * (↑(720 : ℕ) * G 720)) • _ = _
  congr 1
  rw [gauss720_as_phase]
  change s⁻¹ ^ 3 * (↑(720 : ℕ) * (s * t ^ 180)) = t ^ 180
  norm_num only [Nat.cast_ofNat]
  rw [← hs2]
  field_simp

/-- The twelfth normalized gearbox power is minus the identity. -/
theorem gearbox720_pow_twelve :
    U720 ^ 12 = -(1 : Matrix (Fin 720) (Fin 720) ℂ) := by
  rw [show (12 : ℕ) = 3 * 4 by decide, pow_mul, gearbox720_cube, smul_pow,
    ← pow_mul, show (180 : ℕ) * 4 = 720 by decide, show tau 720 ^ 720 = -1 from t_half,
    one_pow, neg_one_smul]

/-- The gearbox realizes the scalar sign of locked Kernel Proposition 8.39. -/
theorem gearbox720_prop839_sign :
    U720 ^ 12 = (omega 720 ^ 360) • (1 : Matrix (Fin 720) (Fin 720) ℂ) := by
  rw [gearbox720_pow_twelve, ← tau_sq 720 (by decide), ← pow_mul,
    show (2 : ℕ) * 360 = 720 by decide, show tau 720 ^ 720 = -1 from t_half, neg_one_smul]

#print axioms gauss720
#print axioms gearbox720_cube
#print axioms gearbox720_pow_twelve
#print axioms gearbox720_prop839_sign

end Ratioque.GearboxGauss
