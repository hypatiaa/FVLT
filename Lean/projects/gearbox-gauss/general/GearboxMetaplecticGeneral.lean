import GearboxGauss
import Mathlib.Tactic

/-!
# General-n Gearbox Metaplectic & Heisenberg-Weyl Algebra

Extends `GearboxGauss` (which proves G1-G3 for every `n >= 2`) with:
- Unitarity of normalized DFT `S`, chirp `D`, parity `P = S^2`, and gearbox `U = S * D`;
- General normalized cube `(U n)^3 = ((Real.sqrt n : ℂ)⁻¹ * G n) • 1` and Gauss sum modulus
  `Complex.normSq (G n) = n`;
- Integer-labeled Heisenberg-Weyl matrices `Weyl n hn a b`, multiplication cocycle `Weyl_mul`,
  and exact wrap laws for both even and odd `n`;
- Full `SL(2, ℤ)` generator covariance (`S`, `D`, `U`, `P`), intertwiner predicate
  `IsWeylIntertwiner`, and the Schur / finite Stone-von Neumann scalar kernel lemma;
- Separation of the two even-`n` sign operations: scalar `(X * Z)^n = -1` vs. diagonal
  non-scalar `D^n = Z^(n/2) = diag((-1)^j)`.

No RH, GRH, or ERH assumptions are used anywhere.
-/

noncomputable section

namespace Ratioque.GearboxGauss

open Complex
open scoped BigOperators Matrix

section UnitaryAndNorm

/-- Normalized positive Fourier operator `S n = (1 / √n) F n`. -/
def S (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  ((Real.sqrt n : ℂ)⁻¹) • F n

/-- Normalized positive Fourier/chirp gearbox operator `U n = S n * D n`. -/
def U (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  S n * D n

/-- Parity involution `P n` sending index `k` to `-k` modulo `n`. -/
def P (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun j k => if (j.val + k.val) % n = 0 then 1 else 0

lemma tau_ne_zero (n : ℕ) : tau n ≠ 0 := by
  unfold tau
  split <;> simp [omega, Complex.exp_ne_zero]

lemma omega_ne_zero (n : ℕ) : omega n ≠ 0 :=
  Complex.exp_ne_zero _

theorem omega_prim (n : ℕ) (hn : 2 ≤ n) : IsPrimitiveRoot (omega n) n :=
  Complex.isPrimitiveRoot_exp n (by omega)

private theorem wheel_orth (n : ℕ) (hn : 2 ≤ n) (j k : Fin n) :
    (∑ l : Fin n, omega n ^ (l.val * k.val) / omega n ^ (j.val * l.val)) =
      if j = k then (n : ℂ) else 0 := by
  let z := omega n ^ k.val / omega n ^ j.val
  have hp := omega_prim n hn
  have hne : omega n ≠ 0 := Complex.exp_ne_zero _
  have hchar (l : Fin n) : omega n ^ (l.val * k.val) / omega n ^ (j.val * l.val) = z ^ l.val := by
    simp only [z, div_pow, ← pow_mul, Nat.mul_comm l.val k.val]
  simp_rw [hchar]
  by_cases h : j = k
  · subst k
    simp [z, hne]
  rw [ite_eq_right h]
  have hz : z ≠ 1 := by
    intro h1
    have he := (div_eq_one_iff_eq (pow_ne_zero j.val hne)).mp h1
    exact h (Fin.ext (hp.pow_inj k.isLt j.isLt he).symm)
  have hpow (a : ℕ) : (omega n ^ a) ^ n = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hp.pow_eq_one, one_pow]
  have hzn : z ^ n = 1 := by simp only [z, div_pow, hpow, div_one]
  rw [Fin.sum_univ_eq_sum_range (fun l => z ^ l) n]
  have hprod : (∑ l ∈ Finset.range n, z ^ l) * (z - 1) = 0 := by
    rw [geom_sum_mul, hzn, sub_self]
  exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hz)

private theorem omega_star_eq_inv (n : ℕ) : star (omega n) = (omega n)⁻¹ := by
  unfold omega
  rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, conj_natCast]
  ring

private theorem tau_star_eq_inv (n : ℕ) : star (tau n) = (tau n)⁻¹ := by
  unfold tau
  split_ifs with h
  · rw [star_pow, omega_star_eq_inv, inv_pow]
  · rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, conj_natCast]
    ring

theorem tau_sq_periodic_z (n : ℕ) (hn : 2 ≤ n) (j q : ℤ) :
    tau n ^ ((j + (n : ℤ) * q) ^ 2) = tau n ^ (j ^ 2) := by
  have ht := tau_ne_zero n
  have hw := (omega_prim n hn).pow_eq_one
  have h2n : (tau n) ^ ((2 * n : ℕ) : ℤ) = 1 := by
    rw [zpow_natCast, pow_mul, tau_sq n hn, hw]
  by_cases hodd : n % 2 = 1
  · have htau_n : (tau n) ^ (n : ℤ) = 1 := by
      rw [zpow_natCast, tau, ite_eq_left hodd, ← pow_mul, Nat.mul_comm ((n + 1) / 2) n,
        pow_mul, hw, one_pow]
    have hexp : (j + (n : ℤ) * q) ^ 2 = j ^ 2 + (n : ℤ) * (2 * j * q + (n : ℤ) * q ^ 2) := by
      ring
    rw [hexp, zpow_add₀ ht, zpow_mul, htau_n, one_zpow, mul_one]
  · have heven : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
    rcases heven with ⟨m, rfl⟩
    have htau_2n : (tau (2 * m)) ^ ((4 * m : ℕ) : ℤ) = 1 := by
      rw [show (4 * m : ℕ) = 2 * (2 * m) by ring]
      exact h2n
    have hexp : (j + ((2 * m : ℕ) : ℤ) * q) ^ 2 =
        j ^ 2 + ((4 * m : ℕ) : ℤ) * (j * q + (m : ℤ) * q ^ 2) := by
      push_cast
      ring
    rw [hexp, zpow_add₀ ht, zpow_mul, htau_2n, one_zpow, mul_one]

private theorem zpow_two_mul_n (n : ℕ) (hn : 2 ≤ n) (m : ℤ) :
    tau n ^ (2 * (n : ℤ) * m) = 1 := by
  have hw := (omega_prim n hn).pow_eq_one
  have h2n : (tau n) ^ ((2 * n : ℕ) : ℤ) = 1 := by
    rw [zpow_natCast, pow_mul, tau_sq n hn, hw]
  rw [show (2 : ℤ) * (n : ℤ) * m = ((2 * n : ℕ) : ℤ) * m by push_cast; ring, zpow_mul, h2n,
    one_zpow]

private theorem wheel_sum_diff (n : ℕ) (hn : 2 ≤ n) (j k : Fin n) :
    (∑ l : Fin n, omega n ^ (l.val * k.val) * star (omega n ^ (l.val * j.val))) =
      if j = k then (n : ℂ) else 0 := by
  have horth := wheel_orth n hn j k
  convert horth using 2 with l
  rw [star_pow, omega_star_eq_inv, inv_pow, ← div_eq_mul_inv, Nat.mul_comm j.val l.val]

private theorem wheel_sum_add (n : ℕ) (hn : 2 ≤ n) (j k : Fin n) :
    (∑ l : Fin n, omega n ^ (j.val * l.val) * omega n ^ (l.val * k.val)) =
      if (j.val + k.val) % n = 0 then (n : ℂ) else 0 := by
  have hp := omega_prim n hn
  let z := omega n ^ (j.val + k.val)
  have hterm (l : Fin n) : omega n ^ (j.val * l.val) * omega n ^ (l.val * k.val) = z ^ l.val := by
    simp only [z, ← pow_mul, ← pow_add]
    congr 1
    ring
  simp_rw [hterm]
  by_cases h : (j.val + k.val) % n = 0
  · rw [ite_eq_left h]
    have hdvd : n ∣ j.val + k.val := Nat.dvd_of_mod_eq_zero h
    rcases hdvd with ⟨m, hm⟩
    have hz1 : z = 1 := by
      simp [z, hm, pow_mul, hp.pow_eq_one]
    simp [hz1]
  · rw [ite_eq_right h]
    have hnotdvd : ¬ (n ∣ j.val + k.val) := fun hd => h (Nat.mod_eq_zero_of_dvd hd)
    have hz : z ≠ 1 := by
      intro h1
      exact hnotdvd (hp.dvd_of_pow_eq_one (j.val + k.val) h1)
    have hzn : z ^ n = 1 := by
      dsimp [z]
      rw [← pow_mul, Nat.mul_comm _ n, pow_mul, hp.pow_eq_one, one_pow]
    rw [Fin.sum_univ_eq_sum_range (fun l => z ^ l) n]
    have hprod : (∑ l ∈ Finset.range n, z ^ l) * (z - 1) = 0 := by
      rw [geom_sum_mul, hzn, sub_self]
    exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hz)

theorem F_conjTranspose_mul (n : ℕ) (hn : 2 ≤ n) :
    (F n)ᴴ * F n = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext j k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  calc
    _ = ∑ l : Fin n, omega n ^ (l.val * k.val) * star (omega n ^ (l.val * j.val)) := by
      apply Finset.sum_congr rfl
      intro l _
      simp only [F, Matrix.conjTranspose_apply]
      rw [mul_comm]
    _ = if j = k then (n : ℂ) else 0 := wheel_sum_diff n hn j k
    _ = (n : ℂ) * (if j = k then 1 else 0) := by split_ifs <;> ring

theorem F_mul_conjTranspose (n : ℕ) (hn : 2 ≤ n) :
    F n * (F n)ᴴ = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext j k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  calc
    _ = ∑ l : Fin n, omega n ^ (l.val * j.val) * star (omega n ^ (l.val * k.val)) := by
      apply Finset.sum_congr rfl
      intro l _
      simp only [F, Matrix.conjTranspose_apply]
      rw [Nat.mul_comm j.val l.val, Nat.mul_comm k.val l.val]
    _ = if k = j then (n : ℂ) else 0 := wheel_sum_diff n hn k j
    _ = (n : ℂ) * (if j = k then 1 else 0) := by
      by_cases h : j = k
      · subst h; simp
      · have h' : k ≠ j := fun e => h e.symm
        simp [h, h']

private lemma sqrt_nat_sq (n : ℕ) : (Real.sqrt n : ℂ) ^ 2 = (n : ℂ) := by
  exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n)

private lemma sqrt_nat_ne_zero (n : ℕ) (hn : 2 ≤ n) : (Real.sqrt n : ℂ) ≠ 0 := by
  have hpos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))
  exact_mod_cast hpos.ne'

theorem S_unitary_left (n : ℕ) (hn : 2 ≤ n) :
    (S n)ᴴ * S n = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hs := sqrt_nat_ne_zero n hn
  have hs2 := sqrt_nat_sq n
  have hstar : star ((Real.sqrt n : ℂ)⁻¹) = (Real.sqrt n : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  calc
    (S n)ᴴ * S n = ((Real.sqrt n : ℂ)⁻¹ * (Real.sqrt n : ℂ)⁻¹) • ((F n)ᴴ * F n) := by
      rw [S, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hstar]
    _ = ((Real.sqrt n : ℂ)⁻¹ * (Real.sqrt n : ℂ)⁻¹ * (n : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [F_conjTranspose_mul n hn, smul_smul]
    _ = (1 : Matrix (Fin n) (Fin n) ℂ) := by
      have h1 : (Real.sqrt n : ℂ)⁻¹ * (Real.sqrt n : ℂ)⁻¹ * (n : ℂ) = 1 := by
        rw [← hs2]
        field_simp
      rw [h1, one_smul]

theorem S_unitary_right (n : ℕ) (hn : 2 ≤ n) :
    S n * (S n)ᴴ = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hs := sqrt_nat_ne_zero n hn
  have hs2 := sqrt_nat_sq n
  have hstar : star ((Real.sqrt n : ℂ)⁻¹) = (Real.sqrt n : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  calc
    S n * (S n)ᴴ = ((Real.sqrt n : ℂ)⁻¹ * (Real.sqrt n : ℂ)⁻¹) • (F n * (F n)ᴴ) := by
      rw [S, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hstar]
    _ = ((Real.sqrt n : ℂ)⁻¹ * (Real.sqrt n : ℂ)⁻¹ * (n : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [F_mul_conjTranspose n hn, smul_smul]
    _ = (1 : Matrix (Fin n) (Fin n) ℂ) := by
      have h1 : (Real.sqrt n : ℂ)⁻¹ * (Real.sqrt n : ℂ)⁻¹ * (n : ℂ) = 1 := by
        rw [← hs2]
        field_simp
      rw [h1, one_smul]

theorem D_unitary_left (n : ℕ) :
    (D n)ᴴ * D n = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm (l : Fin n) : (D n)ᴴ j l * D n l k =
      if l = k then (if j = k then star (tau n ^ (j.val ^ 2)) * tau n ^ (k.val ^ 2) else 0) else 0 := by
    simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hl : l = k
    · subst hl
      by_cases hj : l = j
      · subst hj; simp
      · have hne : j ≠ l := Ne.symm hj
        simp [hj, hne]
    · simp [hl]
  simp_rw [hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  by_cases h : j = k
  · subst h
    simp [star_pow, tau_star_eq_inv, inv_pow, tau_ne_zero]
  · simp [h]

theorem D_unitary_right (n : ℕ) :
    D n * (D n)ᴴ = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm (l : Fin n) : D n j l * (D n)ᴴ l k =
      if l = j then (if j = k then tau n ^ (j.val ^ 2) * star (tau n ^ (k.val ^ 2)) else 0) else 0 := by
    simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hl : l = j
    · subst hl
      by_cases hk : k = l
      · subst hk; simp
      · have hne : l ≠ k := Ne.symm hk
        simp [hk, hne]
    · have hjl : j ≠ l := fun e => hl e.symm
      simp [hl, hjl]
  simp_rw [hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  by_cases h : j = k
  · subst h
    simp [star_pow, tau_star_eq_inv, inv_pow, tau_ne_zero]
  · simp [h]

theorem U_unitary_left (n : ℕ) (hn : 2 ≤ n) :
    (U n)ᴴ * U n = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [U, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (S n)ᴴ (S n) (D n),
    S_unitary_left n hn, Matrix.one_mul, D_unitary_left n]

theorem U_unitary_right (n : ℕ) (hn : 2 ≤ n) :
    U n * (U n)ᴴ = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [U, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (D n) (D n)ᴴ (S n)ᴴ,
    D_unitary_right n, Matrix.one_mul, S_unitary_right n hn]

theorem S_sq_eq_parity (n : ℕ) (hn : 2 ≤ n) : (S n) ^ 2 = P n := by
  have hs := sqrt_nat_ne_zero n hn
  have hs2 := sqrt_nat_sq n
  ext j k
  rw [sq, S, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, Matrix.mul_apply,
    smul_eq_mul]
  change ((Real.sqrt n : ℂ)⁻¹ * (Real.sqrt n : ℂ)⁻¹) *
      (∑ l : Fin n, omega n ^ (j.val * l.val) * omega n ^ (l.val * k.val)) = P n j k
  rw [wheel_sum_add n hn j k, P]
  by_cases h : (j.val + k.val) % n = 0
  · rw [ite_eq_left h, ite_eq_left h, ← hs2]
    field_simp
  · simp [h]

theorem P_sq (n : ℕ) (hn : 2 ≤ n) : (P n) ^ 2 = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have : NeZero n := ⟨by omega⟩
  have hmod (a b : Fin n) : ((a.val + b.val) % n = 0) ↔ a + b = 0 := by
    constructor
    · intro h
      apply Fin.ext
      rw [Fin.val_add, Fin.val_zero]
      exact h
    · intro h
      have hv := congrArg Fin.val h
      rw [Fin.val_add, Fin.val_zero] at hv
      exact hv
  have hval (a b : Fin n) : P n a b = if a + b = 0 then 1 else 0 := by
    by_cases h : a + b = 0
    · simp [P, (hmod a b).mpr h, h]
    · have hn0 : (a.val + b.val) % n ≠ 0 := fun hm => h ((hmod a b).mp hm)
      simp [P, hn0, h]
  ext j k
  rw [sq, Matrix.mul_apply, Matrix.one_apply]
  have hsum : (∑ l : Fin n, P n j l * P n l k) = ∑ l : Fin n, if l = -j then P n (-j) k else 0 := by
    apply Finset.sum_congr rfl
    intro l _
    have hjl : j + l = 0 ↔ l = -j := by
      rw [add_comm, eq_neg_iff_add_eq_zero]
    simp only [hval j l, hjl]
    split_ifs with h
    · subst h; simp
    · simp
  rw [hsum, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), hval (-j) k]
  by_cases hjk : j = k
  · subst hjk
    simp
  · have hnj : -j + k ≠ 0 := fun h => hjk (neg_add_eq_zero.mp h)
    simp [hnj, hjk]

theorem P_conjTranspose (n : ℕ) : (P n)ᴴ = P n := by
  ext j k
  simp [P, Matrix.conjTranspose_apply, add_comm]

theorem S_pow_four (n : ℕ) (hn : 2 ≤ n) : (S n) ^ 4 = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, S_sq_eq_parity n hn, P_sq n hn]

/-- Normalized cube `(U n)^3 = (G n / √n) • 1` from `gearbox_cube` (G3). -/
theorem U_cube_eq (n : ℕ) (hn : 2 ≤ n) :
    (U n) ^ 3 = (((Real.sqrt n : ℂ)⁻¹) * G n) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hs := sqrt_nat_ne_zero n hn
  have hs2 := sqrt_nat_sq n
  rw [U, S, Matrix.smul_mul, smul_pow, gearbox_cube n hn, smul_smul]
  congr 1
  calc
    (Real.sqrt n : ℂ)⁻¹ ^ 3 * ((n : ℂ) * G n) =
        (Real.sqrt n : ℂ)⁻¹ ^ 3 * ((Real.sqrt n : ℂ) ^ 2 * G n) := by rw [hs2]
    _ = (Real.sqrt n : ℂ)⁻¹ * G n := by field_simp

private lemma unitary_pow_left {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (h : Mᴴ * M = 1) (m : ℕ) :
    (M ^ m)ᴴ * (M ^ m) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Mᴴ M (M ^ m), h, Matrix.one_mul, ih]

/-- Unconditional Gauss sum modulus `|G(n)|² = n` derived from `(U n)³` and unitarity. -/
theorem gauss_norm_sq (n : ℕ) (hn : 2 ≤ n) : Complex.normSq (G n) = (n : ℝ) := by
  let c : ℂ := (Real.sqrt n : ℂ)⁻¹ * G n
  have hU3 := unitary_pow_left (U n) (U_unitary_left n hn) 3
  rw [U_cube_eq n hn, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, smul_smul] at hU3
  let zeroFin : Fin n := ⟨0, by omega⟩
  have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M zeroFin zeroFin) hU3
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hentry
  have hnorm1 : Complex.normSq c = 1 := by
    have hre := congrArg Complex.re hentry
    have hst : (star c * c).re = Complex.normSq c := by
      simp [Complex.normSq_apply]
    rw [hst] at hre
    simpa using hre
  have hmul : Complex.normSq (Real.sqrt n : ℂ)⁻¹ * Complex.normSq (G n) = 1 := by
    simpa [c, Complex.normSq_mul] using hnorm1
  have hs2 : Complex.normSq (Real.sqrt n : ℂ) = (n : ℝ) := by
    rw [Complex.normSq_ofReal, ← sq, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [Complex.normSq_inv, hs2] at hmul
  have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  calc
    Complex.normSq (G n) = (n : ℝ) * ((n : ℝ)⁻¹ * Complex.normSq (G n)) := by field_simp
    _ = (n : ℝ) * 1 := by rw [hmul]
    _ = (n : ℝ) := mul_one _

end UnitaryAndNorm

section WeylAndSL2

/-- Integer representative on the `n`-tooth wheel. -/
def residue (n : ℕ) (hn : 2 ≤ n) (a : ℤ) : Fin n :=
  ⟨(a % (n : ℤ)).toNat, by
    have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hnPos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast (by omega : 0 < n)
    have h1 := Int.emod_nonneg a hn0
    have h2 := Int.emod_lt_of_pos a hnPos
    omega⟩

private theorem residue_val (n : ℕ) (hn : 2 ≤ n) (a : ℤ) :
    ((residue n hn a).val : ℤ) = a % (n : ℤ) := by
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold residue
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hn0)

private theorem residue_add (n : ℕ) (hn : 2 ≤ n) (a c : ℤ) :
    residue n hn a + residue n hn c = residue n hn (a + c) := by
  have ha := residue_val n hn a
  have hc := residue_val n hn c
  have hac := residue_val n hn (a + c)
  apply Fin.ext
  have hval : ((residue n hn a + residue n hn c).val : ℤ) = ((residue n hn (a + c)).val : ℤ) := by
    rw [Fin.val_add, Int.natCast_emod, Nat.cast_add, ha, hc, hac, ← Int.add_emod]
  exact Int.ofNat.inj hval

private theorem translation_z (n : ℕ) (hn : 2 ≤ n) (j : Fin n) (a : ℤ) :
    ∃ q : ℤ, ((j + residue n hn a).val : ℤ) = (j.val : ℤ) + a + (n : ℤ) * q := by
  have ha := residue_val n hn a
  have hd : a % (n : ℤ) + (n : ℤ) * (a / (n : ℤ)) = a := Int.emod_add_mul_ediv a n
  rw [Fin.val_add_eq_ite]
  split_ifs with h
  · refine ⟨-(a / (n : ℤ)) - 1, ?_⟩
    rw [Nat.cast_sub h, Nat.cast_add, ha]
    linarith [hd]
  · refine ⟨-(a / (n : ℤ)), ?_⟩
    rw [Nat.cast_add, ha]
    linarith [hd]

/-- Integer-indexed Weyl matrix `τ^(a b) X^a Z^b` on `Fin n`. -/
def Weyl (n : ℕ) (hn : 2 ≤ n) (a b : ℤ) : Matrix (Fin n) (Fin n) ℂ :=
  fun j k => if j = k + residue n hn a then tau n ^ (a * b + 2 * (k.val : ℤ) * b) else 0

/-- Cyclic tooth shift `X = Weyl 1 0`. -/
def X (n : ℕ) (hn : 2 ≤ n) : Matrix (Fin n) (Fin n) ℂ := Weyl n hn 1 0

/-- Clock phase `Z = Weyl 0 1`. -/
def Z (n : ℕ) (hn : 2 ≤ n) : Matrix (Fin n) (Fin n) ℂ := Weyl n hn 0 1

theorem Weyl_zero (n : ℕ) (hn : 2 ≤ n) :
    Weyl n hn 0 0 = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have : NeZero n := ⟨by omega⟩
  have hz : residue n hn 0 = 0 := by
    apply Fin.ext
    have h0 := residue_val n hn 0
    have hz0 : (0 : ℤ) % (n : ℤ) = 0 := Int.zero_emod _
    rw [Fin.val_zero]
    omega
  ext j k
  simp [Weyl, hz, Matrix.one_apply]

theorem Weyl_mul (n : ℕ) (hn : 2 ≤ n) (a b c d : ℤ) :
    Weyl n hn a b * Weyl n hn c d =
      (tau n ^ (b * c - a * d)) • Weyl n hn (a + c) (b + d) := by
  have ht := tau_ne_zero n
  ext j k
  have hsum : (∑ l : Fin n, Weyl n hn a b j l * Weyl n hn c d l k) =
      if j = k + residue n hn (a + c) then
        tau n ^ (a * b + 2 * ((k + residue n hn c).val : ℤ) * b) *
          tau n ^ (c * d + 2 * (k.val : ℤ) * d)
      else 0 := by
    have hrewrite : (∑ l : Fin n, Weyl n hn a b j l * Weyl n hn c d l k) =
        ∑ l : Fin n, if l = k + residue n hn c then
          (if j = k + residue n hn (a + c) then
            tau n ^ (a * b + 2 * ((k + residue n hn c).val : ℤ) * b) *
              tau n ^ (c * d + 2 * (k.val : ℤ) * d)
          else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      simp only [Weyl]
      by_cases h2 : l = k + residue n hn c
      · subst h2
        have hj : j = (k + residue n hn c) + residue n hn a ↔ j = k + residue n hn (a + c) := by
          rw [add_assoc, add_comm (residue n hn c), residue_add n hn a c]
        simp [hj]
      · simp [h2]
    rw [hrewrite, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  rw [Matrix.mul_apply, hsum, Matrix.smul_apply, Weyl, smul_eq_mul]
  split_ifs with hj
  · obtain ⟨q, hq⟩ := translation_z n hn k c
    rw [hq, ← zpow_add₀ ht]
    have hexp : a * b + 2 * ((k.val : ℤ) + c + (n : ℤ) * q) * b + (c * d + 2 * (k.val : ℤ) * d) =
        (b * c - a * d + ((a + c) * (b + d) + 2 * (k.val : ℤ) * (b + d))) +
          2 * (n : ℤ) * (q * b) := by
      ring
    rw [hexp, zpow_add₀ ht, zpow_two_mul_n n hn (q * b), mul_one, zpow_add₀ ht]
  · ring

theorem Weyl_pow (n : ℕ) (hn : 2 ≤ n) (a b : ℤ) (m : ℕ) :
    (Weyl n hn a b) ^ m = Weyl n hn ((m : ℤ) * a) ((m : ℤ) * b) := by
  induction m with
  | zero => simp [Weyl_zero]
  | succ m ih =>
    rw [pow_succ, ih, Weyl_mul]
    have h0 : (m : ℤ) * b * a - (m : ℤ) * a * b = 0 := by ring
    rw [h0, zpow_zero, one_smul]
    push_cast
    ring_nf

theorem Weyl_wrap_even (n : ℕ) (hn : 2 ≤ n) (heven : Even n) (a b u v : ℤ) :
    Weyl n hn (a + (n : ℤ) * u) (b + (n : ℤ) * v) =
      ((-1 : ℂ) ^ (u * b + v * a)) • Weyl n hn a b := by
  have ht := tau_ne_zero n
  rcases heven with ⟨m, rfl⟩
  have hres : residue (m + m) hn (a + ((m + m : ℕ) : ℤ) * u) = residue (m + m) hn a := by
    apply Fin.ext
    have h1 := residue_val (m + m) hn (a + ((m + m : ℕ) : ℤ) * u)
    have h2 := residue_val (m + m) hn a
    have hmod : (a + ((m + m : ℕ) : ℤ) * u) % ((m + m : ℕ) : ℤ) = a % ((m + m : ℕ) : ℤ) := by
      rw [Int.add_mul_emod_self_left]
    omega
  have htau_half : tau (m + m) ^ ((m + m : ℕ) : ℤ) = -1 := by
    have hnotodd : (m + m) % 2 ≠ 1 := by omega
    rw [zpow_natCast, tau, ite_eq_right hnotodd, ← Complex.exp_nat_mul]
    have hexp : ((m + m : ℕ) : ℂ) * (Real.pi * Complex.I / ((m + m : ℕ) : ℂ)) = Real.pi * Complex.I := by
      have hm0 : ((m + m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + m ≠ 0)
      field_simp
    rw [hexp, Complex.exp_pi_mul_I]
  ext j k
  rw [Weyl, hres, Matrix.smul_apply, Weyl, smul_eq_mul]
  split_ifs with hj
  · have hexp : (a + ((m + m : ℕ) : ℤ) * u) * (b + ((m + m : ℕ) : ℤ) * v) +
        2 * (k.val : ℤ) * (b + ((m + m : ℕ) : ℤ) * v) =
        ((m + m : ℕ) : ℤ) * (u * b + v * a) +
          (a * b + 2 * (k.val : ℤ) * b) +
          2 * ((m + m : ℕ) : ℤ) * ((m : ℤ) * u * v + (k.val : ℤ) * v) := by
      push_cast
      ring
    rw [hexp, zpow_add₀ ht, zpow_two_mul_n (m + m) hn, mul_one, zpow_add₀ ht, zpow_mul, htau_half]
  · ring

theorem Weyl_wrap_odd (n : ℕ) (hn : 2 ≤ n) (hodd : Odd n) (a b u v : ℤ) :
    Weyl n hn (a + (n : ℤ) * u) (b + (n : ℤ) * v) = Weyl n hn a b := by
  have ht := tau_ne_zero n
  have hw := (omega_prim n hn).pow_eq_one
  have hmod2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  have htau_n : tau n ^ (n : ℤ) = 1 := by
    rw [zpow_natCast, tau, ite_eq_left hmod2, ← pow_mul, Nat.mul_comm ((n + 1) / 2) n, pow_mul, hw,
      one_pow]
  have hres : residue n hn (a + (n : ℤ) * u) = residue n hn a := by
    apply Fin.ext
    have h1 := residue_val n hn (a + (n : ℤ) * u)
    have h2 := residue_val n hn a
    have hmod : (a + (n : ℤ) * u) % (n : ℤ) = a % (n : ℤ) := Int.add_mul_emod_self_left a n u
    omega
  ext j k
  rw [Weyl, hres, Weyl]
  split_ifs with hj
  · have hexp : (a + (n : ℤ) * u) * (b + (n : ℤ) * v) + 2 * (k.val : ℤ) * (b + (n : ℤ) * v) =
        (a * b + 2 * (k.val : ℤ) * b) +
          (n : ℤ) * (u * b + v * a + (n : ℤ) * u * v + 2 * (k.val : ℤ) * v) := by
      ring
    rw [hexp, zpow_add₀ ht, zpow_mul, htau_n, one_zpow, mul_one]
  · rfl

/-- `D` conjugates `Weyl a b` to `Weyl a (a + b)` (shearing `Z` by `D`). -/
theorem D_weyl_covariance (n : ℕ) (hn : 2 ≤ n) (a b : ℤ) :
    D n * Weyl n hn a b * (D n)ᴴ = Weyl n hn a (a + b) := by
  have ht := tau_ne_zero n
  ext j k
  rw [Matrix.mul_apply]
  have hleft (l : Fin n) : (D n * Weyl n hn a b) j l = tau n ^ (j.val ^ 2) * Weyl n hn a b j l := by
    rw [Matrix.mul_apply]
    simp only [D, Matrix.diagonal_apply]
    have hterm (i : Fin n) :
        (if j = i then tau n ^ (j.val ^ 2) else 0) * Weyl n hn a b i l =
          if i = j then tau n ^ (j.val ^ 2) * Weyl n hn a b j l else 0 := by
      by_cases h : j = i
      · subst h; simp
      · have h' : i ≠ j := fun e => h e.symm
        simp [h, h']
    simp_rw [hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  have houter : (∑ l : Fin n, (D n * Weyl n hn a b) j l * (D n)ᴴ l k) =
      tau n ^ (j.val ^ 2) * Weyl n hn a b j k * star (tau n ^ (k.val ^ 2)) := by
    have hterm (l : Fin n) :
        (D n * Weyl n hn a b) j l * (D n)ᴴ l k =
          if l = k then tau n ^ (j.val ^ 2) * Weyl n hn a b j k * star (tau n ^ (k.val ^ 2))
          else 0 := by
      rw [hleft l]
      simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : l = k
      · subst h; simp
      · have h' : k ≠ l := fun e => h e.symm
        simp [h, h']
    simp_rw [hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  rw [houter, star_pow, tau_star_eq_inv, inv_pow, Weyl, Weyl]
  split_ifs with hj
  · obtain ⟨q, hq⟩ := translation_z n hn k a
    rw [← hj] at hq
    have hsq : ((j.val : ℤ) ^ 2) = ((k.val : ℤ) + a + (n : ℤ) * q) ^ 2 := by rw [hq]
    have htau_j : tau n ^ (j.val ^ 2) = tau n ^ (((k.val : ℤ) + a) ^ 2) := by
      rw [← zpow_natCast, show ((j.val ^ 2 : ℕ) : ℤ) = (j.val : ℤ) ^ 2 by push_cast; ring,
        hsq, tau_sq_periodic_z n hn ((k.val : ℤ) + a) q]
    have htau_k : (tau n ^ (k.val ^ 2))⁻¹ = tau n ^ (-((k.val : ℤ) ^ 2)) := by
      rw [← zpow_natCast, ← zpow_neg]
      simp
    rw [htau_j, htau_k, ← zpow_add₀ ht, ← zpow_add₀ ht]
    congr 1
    ring
  · simp

/-- `S` conjugates `Weyl a b` to `Weyl (-b) a` (90-degree phase-space rotation). -/
theorem S_weyl_covariance (n : ℕ) (hn : 2 ≤ n) (a b : ℤ) :
    S n * Weyl n hn a b * (S n)ᴴ = Weyl n hn (-b) a := by
  have ht := tau_ne_zero n
  have hs := sqrt_nat_ne_zero n hn
  have hs2 := sqrt_nat_sq n
  have hstar : star ((Real.sqrt n : ℂ)⁻¹) = (Real.sqrt n : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hp := omega_prim n hn
  ext j k
  calc
    (S n * Weyl n hn a b * (S n)ᴴ) j k =
        ((Real.sqrt n : ℂ)⁻¹ * (Real.sqrt n : ℂ)⁻¹) *
          (F n * Weyl n hn a b * (F n)ᴴ) j k := by
      have hmat : S n * Weyl n hn a b * (S n)ᴴ =
          ((Real.sqrt n : ℂ)⁻¹ * (Real.sqrt n : ℂ)⁻¹) • (F n * Weyl n hn a b * (F n)ᴴ) := by
        simp only [S, Matrix.conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [hmat, Matrix.smul_apply, smul_eq_mul]
    _ = Weyl n hn (-b) a j k := by
      rw [Matrix.mul_apply]
      have hinner (r : Fin n) : (F n * Weyl n hn a b) j r =
          omega n ^ (j.val * (r + residue n hn a).val) *
            tau n ^ (a * b + 2 * (r.val : ℤ) * b) := by
        rw [Matrix.mul_apply]
        have hterm (l : Fin n) : F n j l * Weyl n hn a b l r =
            if l = r + residue n hn a then
              omega n ^ (j.val * (r + residue n hn a).val) *
                tau n ^ (a * b + 2 * (r.val : ℤ) * b)
            else 0 := by
          simp only [F, Weyl]
          split_ifs with h
          · subst h; rfl
          · simp
        simp_rw [hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
      simp_rw [hinner]
      have hterm_r (r : Fin n) :
          omega n ^ (j.val * (r + residue n hn a).val) *
              tau n ^ (a * b + 2 * (r.val : ℤ) * b) * (F n)ᴴ r k =
            tau n ^ (2 * (j.val : ℤ) * a + a * b) *
              (omega n ^ ((j.val : ℤ) + b - (k.val : ℤ))) ^ r.val := by
        have hFk : (F n)ᴴ r k = (omega n ^ (k.val * r.val))⁻¹ := by
          simp [F, Matrix.conjTranspose_apply, star_pow, omega_star_eq_inv, inv_pow]
        obtain ⟨q, hq⟩ := translation_z n hn r a
        have hw_j : omega n ^ (j.val * (r + residue n hn a).val) =
            tau n ^ (2 * (j.val : ℤ) * ((r.val : ℤ) + a + (n : ℤ) * q)) := by
          rw [← tau_sq n hn, ← pow_mul, ← zpow_natCast]
          congr 1
          push_cast
          rw [hq]
          ring
        have hw_k : (omega n ^ (k.val * r.val))⁻¹ = tau n ^ (-2 * (r.val : ℤ) * (k.val : ℤ)) := by
          rw [← tau_sq n hn, ← pow_mul, ← zpow_natCast, ← zpow_neg]
          congr 1
          push_cast
          ring
        have hpow_r : (omega n ^ ((j.val : ℤ) + b - (k.val : ℤ))) ^ r.val =
            tau n ^ (2 * (r.val : ℤ) * ((j.val : ℤ) + b - (k.val : ℤ))) := by
          rw [← tau_sq n hn, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
          congr 1
          ring
        rw [hFk, hw_j, hw_k, hpow_r, ← zpow_add₀ ht, ← zpow_add₀ ht, ← zpow_add₀ ht]
        have hexp : 2 * (j.val : ℤ) * ((r.val : ℤ) + a + (n : ℤ) * q) +
              (a * b + 2 * (r.val : ℤ) * b) + -2 * (r.val : ℤ) * (k.val : ℤ) =
            (2 * (j.val : ℤ) * a + a * b +
                2 * (r.val : ℤ) * ((j.val : ℤ) + b - (k.val : ℤ))) +
              2 * (n : ℤ) * ((j.val : ℤ) * q) := by
          ring
        rw [hexp, zpow_add₀ ht, zpow_two_mul_n n hn ((j.val : ℤ) * q), mul_one, zpow_add₀ ht]
      simp_rw [hterm_r, ← Finset.mul_sum]
      let z := omega n ^ ((j.val : ℤ) + b - (k.val : ℤ))
      have hdiv : (j = k + residue n hn (-b)) ↔ ((n : ℤ) ∣ (j.val : ℤ) + b - (k.val : ℤ)) := by
        have hb := residue_val n hn (-b)
        have hd : (-b) % (n : ℤ) + (n : ℤ) * ((-b) / (n : ℤ)) = -b := Int.emod_add_mul_ediv (-b) n
        constructor
        · intro h
          have hv := congrArg Fin.val h
          rw [Fin.val_add_eq_ite] at hv
          split_ifs at hv with hlt
          · have hsub : ((k.val + (residue n hn (-b)).val - n : ℕ) : ℤ) =
                (k.val : ℤ) + ((-b) % (n : ℤ)) - (n : ℤ) := by
              rw [Nat.cast_sub hlt, Nat.cast_add, hb]
            have hvz : (j.val : ℤ) = (k.val : ℤ) + ((-b) % (n : ℤ)) - (n : ℤ) := by
              calc
                (j.val : ℤ) = ((k.val + (residue n hn (-b)).val - n : ℕ) : ℤ) := by exact_mod_cast hv
                _ = (k.val : ℤ) + ((-b) % (n : ℤ)) - (n : ℤ) := hsub
            refine ⟨-(((-b) / (n : ℤ)) + 1), ?_⟩
            linarith [hd, hvz]
          · have hadd : ((k.val + (residue n hn (-b)).val : ℕ) : ℤ) =
                (k.val : ℤ) + ((-b) % (n : ℤ)) := by
              rw [Nat.cast_add, hb]
            have hvz : (j.val : ℤ) = (k.val : ℤ) + ((-b) % (n : ℤ)) := by
              calc
                (j.val : ℤ) = ((k.val + (residue n hn (-b)).val : ℕ) : ℤ) := by exact_mod_cast hv
                _ = (k.val : ℤ) + ((-b) % (n : ℤ)) := hadd
            refine ⟨-((-b) / (n : ℤ)), ?_⟩
            linarith [hd, hvz]
        · rintro ⟨m, hm⟩
          apply Fin.ext
          have h1 : (j.val : ℤ) = (k.val : ℤ) - b + (n : ℤ) * m := by omega
          have h4 : (j.val : ℤ) % (n : ℤ) = ((k.val : ℤ) - b) % (n : ℤ) := by
            rw [h1, Int.add_mul_emod_self_left]
          have hjlt : (j.val : ℤ) < (n : ℤ) := by exact_mod_cast j.isLt
          have hjnn : 0 ≤ (j.val : ℤ) := Nat.cast_nonneg _
          have h5 : (j.val : ℤ) % (n : ℤ) = (j.val : ℤ) := Int.emod_eq_of_lt hjnn hjlt
          have hkres : (((k + residue n hn (-b)).val : ℕ) : ℤ) = ((k.val : ℤ) - b) % (n : ℤ) := by
            rw [Fin.val_add, Int.natCast_emod, Nat.cast_add, hb, Int.add_emod, Int.emod_emod,
              ← Int.add_emod, ← sub_eq_add_neg]
          have hinj : (j.val : ℤ) = ((k + residue n hn (-b)).val : ℤ) := by omega
          exact Int.ofNat.inj hinj
      rw [Weyl]
      by_cases hj : j = k + residue n hn (-b)
      · rw [ite_eq_left hj]
        obtain ⟨m, hm⟩ := hdiv.mp hj
        have hz1 : z = 1 := by
          simp only [z, hm, zpow_mul, zpow_natCast, hp.pow_eq_one, one_zpow]
        have hsum_n : (∑ r : Fin n, z ^ r.val) = (n : ℂ) := by
          simp [hz1]
        have hj_eq : (j.val : ℤ) = (k.val : ℤ) - b + (n : ℤ) * m := by omega
        have hphase : tau n ^ (2 * (j.val : ℤ) * a + a * b) =
            tau n ^ ((-b) * a + 2 * (k.val : ℤ) * a) := by
          rw [hj_eq]
          have hexp : 2 * ((k.val : ℤ) - b + (n : ℤ) * m) * a + a * b =
              ((-b) * a + 2 * (k.val : ℤ) * a) + 2 * (n : ℤ) * (m * a) := by
            ring
          rw [hexp, zpow_add₀ ht, zpow_two_mul_n n hn (m * a), mul_one]
        rw [hsum_n, hphase]
        calc
          (Real.sqrt n : ℂ)⁻¹ * (Real.sqrt n : ℂ)⁻¹ *
              (tau n ^ ((-b) * a + 2 * (k.val : ℤ) * a) * (n : ℂ)) =
              ((Real.sqrt n : ℂ)⁻¹ * (Real.sqrt n : ℂ)⁻¹ * (Real.sqrt n : ℂ) ^ 2) *
                tau n ^ ((-b) * a + 2 * (k.val : ℤ) * a) := by rw [hs2]; ring
          _ = tau n ^ ((-b) * a + 2 * (k.val : ℤ) * a) := by field_simp
      · rw [ite_eq_right hj]
        have hnotdvd : ¬ ((n : ℤ) ∣ (j.val : ℤ) + b - (k.val : ℤ)) := fun hd => hj (hdiv.mpr hd)
        have hord : orderOf (omega n) = n := hp.eq_orderOf.symm
        have hz : z ≠ 1 := by
          intro h1
          change omega n ^ ((j.val : ℤ) + b - (k.val : ℤ)) = 1 at h1
          have hpow_dvd : (n : ℤ) ∣ (j.val : ℤ) + b - (k.val : ℤ) := by
            rcases le_or_gt 0 ((j.val : ℤ) + b - (k.val : ℤ)) with he | he
            · lift (j.val : ℤ) + b - (k.val : ℤ) to ℕ using he with e heq
              rw [zpow_natCast] at h1
              exact Int.natCast_dvd_natCast.mpr (hp.dvd_of_pow_eq_one e h1)
            · have hneg1 : omega n ^ (-((j.val : ℤ) + b - (k.val : ℤ))) = 1 := by
                rw [zpow_neg, h1, inv_one]
              have hnn : 0 ≤ -((j.val : ℤ) + b - (k.val : ℤ)) := by omega
              lift -((j.val : ℤ) + b - (k.val : ℤ)) to ℕ using hnn with e heq
              rw [zpow_natCast] at hneg1
              have hdvd : (n : ℤ) ∣ (e : ℤ) := Int.natCast_dvd_natCast.mpr (hp.dvd_of_pow_eq_one e hneg1)
              have hdvd' : (n : ℤ) ∣ -((j.val : ℤ) + b - (k.val : ℤ)) := by simpa [← heq] using hdvd
              exact dvd_neg.mp hdvd'
          exact hnotdvd hpow_dvd
        have hzn : z ^ n = 1 := by
          dsimp [z]
          rw [← zpow_natCast, ← zpow_mul, mul_comm _ (n : ℤ), zpow_mul, zpow_natCast,
            hp.pow_eq_one, one_zpow]
        have hsum0 : (∑ r : Fin n, z ^ r.val) = 0 := by
          rw [Fin.sum_univ_eq_sum_range (fun r => z ^ r) n]
          have hprod : (∑ r ∈ Finset.range n, z ^ r) * (z - 1) = 0 := by
            rw [geom_sum_mul, hzn, sub_self]
          exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hz)
        rw [hsum0]
        ring

/-- General-`n` positive Fourier/chirp Weyl covariance (`U * Weyl a b * Uᴴ = Weyl (-a - b) a`). -/
theorem U_weyl_covariance (n : ℕ) (hn : 2 ≤ n) (a b : ℤ) :
    U n * Weyl n hn a b * (U n)ᴴ = Weyl n hn (-a - b) a := by
  calc
    U n * Weyl n hn a b * (U n)ᴴ = S n * (D n * Weyl n hn a b * (D n)ᴴ) * (S n)ᴴ := by
      simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = S n * Weyl n hn a (a + b) * (S n)ᴴ := by rw [D_weyl_covariance n hn a b]
    _ = Weyl n hn (-(a + b)) a := S_weyl_covariance n hn a (a + b)
    _ = Weyl n hn (-a - b) a := by congr 1; ring

/-- `P = S²` conjugates `Weyl a b` to `Weyl (-a) (-b)`. -/
theorem P_weyl_covariance (n : ℕ) (hn : 2 ≤ n) (a b : ℤ) :
    P n * Weyl n hn a b * (P n)ᴴ = Weyl n hn (-a) (-b) := by
  calc
    P n * Weyl n hn a b * (P n)ᴴ = S n * (S n * Weyl n hn a b * (S n)ᴴ) * (S n)ᴴ := by
      simp only [← S_sq_eq_parity n hn, sq, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = S n * Weyl n hn (-b) a * (S n)ᴴ := by rw [S_weyl_covariance n hn a b]
    _ = Weyl n hn (-a) (-b) := S_weyl_covariance n hn (-b) a

/-- `M` intertwines the finite Heisenberg-Weyl representation via `g ∈ SL(2, ℤ)`. -/
def IsWeylIntertwiner (n : ℕ) (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℂ)
    (g : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∀ a b : ℤ,
    M * Weyl n hn a b =
      Weyl n hn (g 0 0 * a + g 0 1 * b) (g 1 0 * a + g 1 1 * b) * M

private def S_sl2 : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]
private def D_sl2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, 1]
private def U_sl2 : Matrix (Fin 2) (Fin 2) ℤ := !![-1, -1; 1, 0]

theorem S_intertwines (n : ℕ) (hn : 2 ≤ n) : IsWeylIntertwiner n hn (S n) S_sl2 := by
  intro a b
  have hcov := S_weyl_covariance n hn a b
  have h := congrArg (· * S n) hcov
  simp only [Matrix.mul_assoc, S_unitary_left n hn, Matrix.mul_one] at h
  convert h using 2
  simp [S_sl2]

theorem D_intertwines (n : ℕ) (hn : 2 ≤ n) : IsWeylIntertwiner n hn (D n) D_sl2 := by
  intro a b
  have hcov := D_weyl_covariance n hn a b
  have h := congrArg (· * D n) hcov
  simp only [Matrix.mul_assoc, D_unitary_left n, Matrix.mul_one] at h
  convert h using 2
  simp [D_sl2]

theorem U_intertwines (n : ℕ) (hn : 2 ≤ n) : IsWeylIntertwiner n hn (U n) U_sl2 := by
  intro a b
  have hcov := U_weyl_covariance n hn a b
  have h := congrArg (· * U n) hcov
  simp only [Matrix.mul_assoc, U_unitary_left n hn, Matrix.mul_one] at h
  convert h using 2
  simp [U_sl2]
  ring

theorem intertwiner_one (n : ℕ) (hn : 2 ≤ n) :
    IsWeylIntertwiner n hn (1 : Matrix (Fin n) (Fin n) ℂ) 1 := by
  intro a b
  simp

theorem intertwiner_mul (n : ℕ) (hn : 2 ≤ n)
    {M N : Matrix (Fin n) (Fin n) ℂ} {g h : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsWeylIntertwiner n hn M g) (hN : IsWeylIntertwiner n hn N h) :
    IsWeylIntertwiner n hn (M * N) (g * h) := by
  intro a b
  rw [Matrix.mul_assoc, hN a b, ← Matrix.mul_assoc, hM _ _, Matrix.mul_assoc]
  congr 2
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem intertwiner_pow (n : ℕ) (hn : 2 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℂ} {g : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsWeylIntertwiner n hn M g) (m : ℕ) :
    IsWeylIntertwiner n hn (M ^ m) (g ^ m) := by
  induction m with
  | zero => simp [intertwiner_one]
  | succ m ih =>
    rw [pow_succ', pow_succ']
    exact intertwiner_mul n hn hM ih

theorem U_cube_intertwines_one (n : ℕ) (hn : 2 ≤ n) :
    IsWeylIntertwiner n hn ((U n) ^ 3) 1 := by
  have h : U_sl2 ^ 3 = 1 := by decide
  rw [← h]
  exact intertwiner_pow n hn (U_intertwines n hn) 3

/-- Schur / Stone-von Neumann kernel: any matrix commuting with all `Weyl a b` is scalar. -/
theorem Weyl_commutant_scalar (n : ℕ) (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℂ)
    (hcomm : ∀ a b : ℤ, M * Weyl n hn a b = Weyl n hn a b * M) :
    ∃ c : ℂ, M = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have : NeZero n := ⟨by omega⟩
  have hZ : M * Z n hn = Z n hn * M := hcomm 0 1
  have hX : M * X n hn = X n hn * M := hcomm 1 0
  have hp := omega_prim n hn
  have hz_res : residue n hn 0 = 0 := by
    apply Fin.ext
    have h0 := residue_val n hn 0
    have hz0 : (0 : ℤ) % (n : ℤ) = 0 := Int.zero_emod _
    rw [Fin.val_zero]
    omega
  have hZ_entry (j k : Fin n) : Z n hn j k = if j = k then omega n ^ k.val else 0 := by
    simp only [Z, Weyl, hz_res, add_zero, zero_mul, zero_add]
    split_ifs
    · rw [← tau_sq n hn, ← pow_mul, ← zpow_natCast]
      congr 1
      push_cast
      ring
    · rfl
  have hdiag (j k : Fin n) (hjk : j ≠ k) : M j k = 0 := by
    have hent := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A j k) hZ
    rw [Matrix.mul_apply, Matrix.mul_apply] at hent
    have hL : (∑ l : Fin n, M j l * Z n hn l k) = M j k * omega n ^ k.val := by
      have ht (l : Fin n) : M j l * Z n hn l k = if l = k then M j k * omega n ^ k.val else 0 := by
        rw [hZ_entry]
        split_ifs with h
        · subst h; rfl
        · ring
      simp_rw [ht, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    have hR : (∑ l : Fin n, Z n hn j l * M l k) = omega n ^ j.val * M j k := by
      have ht' (l : Fin n) : Z n hn j l * M l k = if l = j then omega n ^ j.val * M j k else 0 := by
        rw [hZ_entry]
        by_cases hlj : j = l
        · subst hlj; simp
        · have hjl' : l ≠ j := fun e => hlj e.symm
          simp [hlj, hjl']
      simp_rw [ht', Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    rw [hL, hR] at hent
    have hdiff : M j k * (omega n ^ k.val - omega n ^ j.val) = 0 := by linear_combination hent
    have hne : omega n ^ k.val - omega n ^ j.val ≠ 0 := by
      intro h0
      have he := sub_eq_zero.mp h0
      exact hjk (Fin.ext (hp.pow_inj k.isLt j.isLt he).symm)
    exact (mul_eq_zero.mp hdiff).resolve_right hne
  have hx_val : (residue n hn 1).val = 1 := by
    have h1 := residue_val n hn 1
    have h1eq : (1 : ℤ) % (n : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hn)
    omega
  have hX_entry (j k : Fin n) : X n hn j k = if j = k + residue n hn 1 then 1 else 0 := by
    simp [X, Weyl]
  have hstep (k : Fin n) : M (k + residue n hn 1) (k + residue n hn 1) = M k k := by
    have hent := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A (k + residue n hn 1) k) hX
    rw [Matrix.mul_apply, Matrix.mul_apply] at hent
    have hL : (∑ l : Fin n, M (k + residue n hn 1) l * X n hn l k) =
        M (k + residue n hn 1) (k + residue n hn 1) := by
      have ht (l : Fin n) :
          M (k + residue n hn 1) l * X n hn l k =
            if l = k + residue n hn 1 then M (k + residue n hn 1) (k + residue n hn 1) else 0 := by
        rw [hX_entry]
        split_ifs with h
        · subst h; simp
        · ring
      simp_rw [ht, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    have hR : (∑ l : Fin n, X n hn (k + residue n hn 1) l * M l k) = M k k := by
      have ht (l : Fin n) :
          X n hn (k + residue n hn 1) l * M l k = if l = k then M k k else 0 := by
        rw [hX_entry]
        by_cases hlk : k + residue n hn 1 = l + residue n hn 1
        · have hlk' : l = k := (add_right_cancel hlk).symm
          subst hlk'
          simp
        · have hlk' : l ≠ k := fun e => hlk (by subst e; rfl)
          simp [hlk, hlk']
      simp_rw [ht, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    rw [hL, hR] at hent
    exact hent
  have hconst_nat (m : ℕ) : ∀ (hm : m < n), M ⟨m, hm⟩ ⟨m, hm⟩ = M ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hm0 : m < n := Nat.lt_of_succ_lt hm
      have h1 : (⟨m, hm0⟩ : Fin n) + residue n hn 1 = ⟨m + 1, hm⟩ := by
        apply Fin.ext
        rw [Fin.val_add, hx_val, Nat.mod_eq_of_lt hm]
      rw [← h1, hstep ⟨m, hm0⟩, ih hm0]
  refine ⟨M ⟨0, by omega⟩ ⟨0, by omega⟩, ?_⟩
  ext j k
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hjk : j = k
  · subst hjk
    simp only [ite_true, mul_one]
    exact hconst_nat j.val j.isLt
  · simp [hjk, hdiag j k hjk]

end WeylAndSL2

section TwoEvenOperations

/-- Even `n`: `(X * Z)^n = -1` (pure scalar sign, `NOTE.md` §3). -/
theorem XZ_pow_n_even (n : ℕ) (hn : 2 ≤ n) (heven : Even n) :
    (X n hn * Z n hn) ^ n = -(1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hXZ : X n hn * Z n hn = (tau n ^ (-1 : ℤ)) • Weyl n hn 1 1 := by
    rw [X, Z, Weyl_mul]
    simp
  rcases heven with ⟨m, rfl⟩
  have hnotodd : (m + m) % 2 ≠ 1 := by omega
  have htau_half : tau (m + m) ^ ((m + m : ℕ) : ℤ) = -1 := by
    rw [zpow_natCast, tau, ite_eq_right hnotodd, ← Complex.exp_nat_mul]
    have hexp : ((m + m : ℕ) : ℂ) * (Real.pi * Complex.I / ((m + m : ℕ) : ℂ)) = Real.pi * Complex.I := by
      have hm0 : ((m + m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + m ≠ 0)
      field_simp
    rw [hexp, Complex.exp_pi_mul_I]
  have hneg : (tau (m + m) ^ (-1 : ℤ)) ^ (m + m) = -1 := by
    rw [← zpow_natCast, ← zpow_mul, neg_one_mul, zpow_neg, htau_half, inv_neg, inv_one]
  rw [hXZ, smul_pow, Weyl_pow, mul_one, hneg, neg_one_smul]
  have hwrap := Weyl_wrap_even (m + m) hn ⟨m, rfl⟩ 0 0 1 1
  simp only [zero_add, mul_one, mul_zero, add_zero] at hwrap
  rw [hwrap, Weyl_zero, zpow_zero, one_smul]

/-- Odd `n`: `(X * Z)^n = 1`. -/
theorem XZ_pow_n_odd (n : ℕ) (hn : 2 ≤ n) (hodd : Odd n) :
    (X n hn * Z n hn) ^ n = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hw := (omega_prim n hn).pow_eq_one
  have hmod2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  have htau_n : tau n ^ (n : ℤ) = 1 := by
    rw [zpow_natCast, tau, ite_eq_left hmod2, ← pow_mul, Nat.mul_comm ((n + 1) / 2) n, pow_mul, hw,
      one_pow]
  have hXZ : X n hn * Z n hn = (tau n ^ (-1 : ℤ)) • Weyl n hn 1 1 := by
    rw [X, Z, Weyl_mul]
    simp
  have hpos : (tau n ^ (-1 : ℤ)) ^ n = 1 := by
    rw [← zpow_natCast, ← zpow_mul, neg_one_mul, zpow_neg, htau_n, inv_one]
  rw [hXZ, smul_pow, Weyl_pow, mul_one, hpos, one_smul]
  have hwrap := Weyl_wrap_odd n hn hodd 0 0 1 1
  simp only [zero_add, mul_one] at hwrap
  rw [hwrap, Weyl_zero]

/-- Even `n`: `D^n = diag((-1)^j)` (non-scalar parity operator, `NOTE.md` §3). -/
theorem D_pow_n_even (n : ℕ) (hn : 2 ≤ n) (heven : Even n) :
    (D n) ^ n = Matrix.diagonal (fun j : Fin n => (-1 : ℂ) ^ j.val) := by
  have hnotodd : n % 2 ≠ 1 := by
    rcases heven with ⟨m, rfl⟩
    omega
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have htau_n : tau n ^ n = -1 := by
    rw [tau, ite_eq_right hnotodd, ← Complex.exp_nat_mul]
    have hexp : (n : ℂ) * (Real.pi * Complex.I / (n : ℂ)) = Real.pi * Complex.I := by field_simp
    rw [hexp, Complex.exp_pi_mul_I]
  rw [D, Matrix.diagonal_pow]
  ext j k
  simp only [Matrix.diagonal_apply, Pi.pow_apply]
  split_ifs
  · rw [← pow_mul, Nat.mul_comm (j.val ^ 2) n, pow_mul, htau_n]
    have hpar : (j.val ^ 2) % 2 = j.val % 2 := by
      rcases Nat.even_or_odd j.val with ⟨t, ht⟩ | ⟨t, ht⟩ <;> simp [ht, sq] <;> ring_nf <;> omega
    calc
      (-1 : ℂ) ^ (j.val ^ 2) = (-1 : ℂ) ^ ((j.val ^ 2) % 2) := by
        conv_lhs => rw [← Nat.div_add_mod (j.val ^ 2) 2]
        rw [pow_add, pow_mul]
        norm_num
      _ = (-1 : ℂ) ^ (j.val % 2) := by rw [hpar]
      _ = (-1 : ℂ) ^ j.val := by
        conv_rhs => rw [← Nat.div_add_mod j.val 2]
        rw [pow_add, pow_mul]
        norm_num
  · rfl

/-- Even `n`: `D^n = Weyl 0 (n/2) = Z^(n/2)`. -/
theorem D_pow_n_eq_Weyl_half (n : ℕ) (hn : 2 ≤ n) (heven : Even n) :
    (D n) ^ n = Weyl n hn 0 (n / 2 : ℕ) := by
  rw [D_pow_n_even n hn heven]
  rcases heven with ⟨m, rfl⟩
  have : NeZero (m + m) := ⟨by omega⟩
  have hnotodd : (m + m) % 2 ≠ 1 := by omega
  have hm_eq : (m + m) / 2 = m := by omega
  have htau_half : tau (m + m) ^ ((m + m : ℕ) : ℤ) = -1 := by
    rw [zpow_natCast, tau, ite_eq_right hnotodd, ← Complex.exp_nat_mul]
    have h0 : ((m + m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + m ≠ 0)
    have hexp : ((m + m : ℕ) : ℂ) * (Real.pi * Complex.I / ((m + m : ℕ) : ℂ)) = Real.pi * Complex.I := by
      field_simp
    rw [hexp, Complex.exp_pi_mul_I]
  have hz_res : residue (m + m) hn 0 = 0 := by
    apply Fin.ext
    have h0 := residue_val (m + m) hn 0
    have hz0 : (0 : ℤ) % ((m + m : ℕ) : ℤ) = 0 := Int.zero_emod _
    rw [Fin.val_zero]
    omega
  ext j k
  simp only [Matrix.diagonal_apply, Weyl, hz_res, add_zero, zero_mul, zero_add, hm_eq]
  split_ifs with h
  · rw [show (2 : ℤ) * (k.val : ℤ) * (m : ℤ) = ((m + m : ℕ) : ℤ) * (k.val : ℤ) by push_cast; ring,
      zpow_mul, htau_half, zpow_natCast, h]
  · rfl

/-- Even `n`: `D^n` is NOT a scalar multiple of the identity (`NOTE.md` §3). -/
theorem D_pow_n_not_scalar_even (n : ℕ) (hn : 2 ≤ n) (heven : Even n) :
    ¬ ∃ c : ℂ, (D n) ^ n = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rintro ⟨c, hc⟩
  rw [D_pow_n_even n hn heven] at hc
  have h0 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M ⟨0, by omega⟩ ⟨0, by omega⟩) hc
  have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M ⟨1, by omega⟩ ⟨1, by omega⟩) hc
  simp only [Matrix.diagonal_apply, pow_zero, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, pow_one] at h0 h1
  norm_num [← h0] at h1

/-- Even `n`: `D^(2n) = 1`. -/
theorem D_pow_two_n_even (n : ℕ) (hn : 2 ≤ n) (heven : Even n) :
    (D n) ^ (2 * n) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [mul_comm, pow_mul, D_pow_n_even n hn heven]
  ext j k
  rw [sq, Matrix.mul_apply, Matrix.one_apply]
  have hterm (l : Fin n) :
      Matrix.diagonal (fun i : Fin n => (-1 : ℂ) ^ i.val) j l *
          Matrix.diagonal (fun i : Fin n => (-1 : ℂ) ^ i.val) l k =
        if l = j then (if j = k then ((-1 : ℂ) ^ j.val) ^ 2 else 0) else 0 := by
    simp only [Matrix.diagonal_apply]
    by_cases hl : l = j
    · subst hl
      by_cases hk : l = k
      · subst hk; simp [sq]
      · simp [hk]
    · have hjl : j ≠ l := fun e => hl e.symm
      simp [hl, hjl]
  simp_rw [hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  by_cases hjk : j = k
  · subst hjk
    simp only [ite_true]
    rw [← pow_mul, Nat.mul_comm j.val 2, pow_mul]
    norm_num
  · simp [hjk]

/-- Odd `n`: `D^n = 1`. -/
theorem D_pow_n_odd (n : ℕ) (hn : 2 ≤ n) (hodd : Odd n) :
    (D n) ^ n = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hw := (omega_prim n hn).pow_eq_one
  have hmod2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  have htau_n : tau n ^ n = 1 := by
    rw [tau, ite_eq_left hmod2, ← pow_mul, Nat.mul_comm ((n + 1) / 2) n, pow_mul, hw, one_pow]
  rw [D, Matrix.diagonal_pow]
  ext j k
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.pow_apply]
  split_ifs
  · rw [← pow_mul, Nat.mul_comm (j.val ^ 2) n, pow_mul, htau_n, one_pow]
  · rfl

end TwoEvenOperations

#print axioms F_conjTranspose_mul
#print axioms S_unitary_left
#print axioms U_unitary_left
#print axioms S_sq_eq_parity
#print axioms S_pow_four
#print axioms U_cube_eq
#print axioms gauss_norm_sq
#print axioms Weyl_mul
#print axioms Weyl_wrap_even
#print axioms Weyl_wrap_odd
#print axioms S_weyl_covariance
#print axioms D_weyl_covariance
#print axioms U_weyl_covariance
#print axioms P_weyl_covariance
#print axioms U_cube_intertwines_one
#print axioms Weyl_commutant_scalar
#print axioms XZ_pow_n_even
#print axioms XZ_pow_n_odd
#print axioms D_pow_n_even
#print axioms D_pow_n_eq_Weyl_half
#print axioms D_pow_n_not_scalar_even
#print axioms D_pow_two_n_even
#print axioms D_pow_n_odd

end Ratioque.GearboxGauss
