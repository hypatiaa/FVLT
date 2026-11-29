import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section

namespace Ratioque.GearboxGauss

open Complex

/-- ω = e^{2πi/n}. -/
def omega (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

/-- τ: ω^{(n+1)/2} for odd n, e^{πi/n} for even n. -/
def tau (n : ℕ) : ℂ :=
  if n % 2 = 1 then omega n ^ ((n + 1) / 2) else Complex.exp (Real.pi * Complex.I / n)

/-- Fourier step, F_jk = ω^{jk}. -/
def F (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := fun j k => omega n ^ ((j : ℕ) * k)

/-- Phase step, D = diag(τ^{j²}). -/
def D (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun j => tau n ^ ((j : ℕ) ^ 2)

/-- The wheel's quadratic Gauss sum. -/
def G (n : ℕ) : ℂ := ∑ j : Fin n, tau n ^ ((j : ℕ) ^ 2)

private theorem omega_primitive (n : ℕ) (hn : 2 ≤ n) : IsPrimitiveRoot (omega n) n :=
  Complex.isPrimitiveRoot_exp n (by omega)

/-- **G1.** -/
theorem tau_sq (n : ℕ) (hn : 2 ≤ n) : tau n ^ 2 = omega n := by
  by_cases h : n % 2 = 1
  · rw [tau, ite_eq_left h, ← pow_mul, show ((n+1)/2)*2 = n+1 by omega, pow_succ,
      (omega_primitive n hn).pow_eq_one, one_mul]
  · rw [tau, ite_eq_right h, omega, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring

/-- **G2.** -/
theorem tau_sq_periodic (n : ℕ) (hn : 2 ≤ n) (j : ℕ) : tau n ^ ((j + n) ^ 2) = tau n ^ (j ^ 2) := by
  have hw := (omega_primitive n hn).pow_eq_one
  by_cases h : n % 2 = 1
  · have hp : tau n ^ n = 1 := by
      rw [tau, ite_eq_left h, ← pow_mul, Nat.mul_comm ((n + 1) / 2) n, pow_mul, hw, one_pow]
    rw [show (j+n)^2 = j^2 + n*(2*j+n) by ring, pow_add, pow_mul, hp, one_pow, mul_one]
  · have he : n / 2 * 2 = n := by omega
    have hperiod : tau n ^ (2*n) = 1 := by rw [pow_mul, tau_sq n hn, hw]
    have heq : (j+n)^2 = j^2 + (2*n)*(j+n/2) := by
      calc
        _ = j^2 + (2*n)*j + n*n := by ring
        _ = j^2 + (2*n)*j + n*(n/2*2) := by rw [he]
        _ = _ := by ring
    rw [heq, pow_add, pow_mul, hperiod, one_pow, mul_one]

private theorem chirp_add (n : ℕ) (hn : 2 ≤ n) (a b : Fin n) :
    tau n ^ ((a + b).val ^ 2) =
      tau n ^ (a.val ^ 2) * tau n ^ (b.val ^ 2) * omega n ^ (a.val*b.val) := by
  have hwrap : tau n ^ ((a+b).val ^ 2) = tau n ^ ((a.val+b.val)^2) := by
    rw [Fin.val_add_eq_ite]
    split_ifs with h
    · rw [← tau_sq_periodic n hn (a.val+b.val-n), Nat.sub_add_cancel h]
    · rfl
  rw [hwrap, show (a.val+b.val)^2 = a.val^2+b.val^2+2*(a.val*b.val) by ring,
      pow_add, pow_add, pow_mul, tau_sq n hn]

private theorem wheel_orthogonal (n : ℕ) (hn : 2 ≤ n) (j k : Fin n) :
    (∑ l : Fin n, omega n ^ (l.val*k.val) / omega n ^ (j.val*l.val)) =
      if j = k then (n : ℂ) else 0 := by
  let z := omega n ^ k.val / omega n ^ j.val
  have hp := omega_primitive n hn
  have hne : omega n ≠ 0 := Complex.exp_ne_zero _
  have hchar (l : Fin n) : omega n ^ (l.val*k.val) / omega n ^ (j.val*l.val) = z ^ l.val := by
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
  have hpow (a : ℕ) : (omega n ^ a)^n = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hp.pow_eq_one, one_pow]
  have hzn : z^n = 1 := by simp only [z, div_pow, hpow, div_one]
  rw [Fin.sum_univ_eq_sum_range (fun l => z^l) n]
  have hprod : (∑ l ∈ Finset.range n, z^l) * (z-1) = 0 := by
    rw [geom_sum_mul, hzn, sub_self]
  exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hz)

private lemma cube_fourier_add (n : ℕ) (hn : 2 ≤ n) (a b c : Fin n) :
    omega n ^ ((a+b).val*c.val) = omega n ^ (a.val*c.val) * omega n ^ (b.val*c.val) := by
  have hred := pow_mod_orderOf (omega n) (a.val + b.val)
  rw [← (omega_primitive n hn).eq_orderOf] at hred
  change omega n ^ (((a.val+b.val)%n)*c.val) = _
  rw [pow_mul, hred, ← pow_mul, Nat.add_mul, pow_add]

private lemma cube_entry (n : ℕ) (j k : Fin n) :
    (F n * D n) j k = omega n ^ (j.val*k.val) * tau n ^ (k.val^2) := by
  simp [D, Matrix.mul_diagonal, F]

private lemma cube_square (n : ℕ) (hn : 2 ≤ n) (j k : Fin n) :
    ((F n * D n)^2) j k =
      G n / (tau n ^ (j.val^2) * omega n ^ (j.val*k.val)) := by
  have ht : tau n ≠ 0 := by
    unfold tau
    split <;> simp [omega, Complex.exp_ne_zero]
  have hw : omega n ≠ 0 := Complex.exp_ne_zero _
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ hw))).2
  rw [sq, Matrix.mul_apply, Finset.sum_mul]
  calc
    _ = ∑ l : Fin n, tau n ^ (((j+k)+l).val^2) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [cube_entry, cube_entry, chirp_add n hn (j+k) l, chirp_add n hn j k,
        cube_fourier_add n hn j k l, Nat.mul_comm k.val l.val]
      ring
    _ = G n := by
      have : NeZero n := ⟨by omega⟩
      exact Equiv.sum_comp (Equiv.addLeft (j+k)) (fun l : Fin n => tau n ^ (l.val^2))

/-- **G3.** Three gearbox steps are the scalar n·G. -/
theorem gearbox_cube (n : ℕ) (hn : 2 ≤ n) : (F n * D n) ^ 3 = ((n : ℂ) * G n) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  classical
  ext j k
  have ht : tau n ≠ 0 := by
    unfold tau
    split <;> simp [omega, Complex.exp_ne_zero]
  rw [pow_succ, Matrix.mul_apply]
  calc
    _ = (G n * tau n ^ (k.val^2) / tau n ^ (j.val^2)) *
        (∑ l : Fin n, omega n ^ (l.val*k.val) / omega n ^ (j.val*l.val)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [cube_square n hn, cube_entry]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      rw [wheel_orthogonal n hn]
      by_cases h : j = k
      · subst k
        simp [ht, mul_comm]
      · simp [h]

end Ratioque.GearboxGauss

end
