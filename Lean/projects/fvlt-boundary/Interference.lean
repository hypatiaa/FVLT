import Mathlib

noncomputable section
namespace FVLT.Boundary
open scoped ComplexConjugate
variable {N : ℕ} [NeZero N]

def pairing {I : Type} [Fintype I] (x y : I → ℂ) : ℂ := ∑ i, conj (x i) * y i

theorem raw_parseval (x y : ZMod N → ℂ) :
    pairing (ZMod.dft x) (ZMod.dft y) = (N : ℂ) * pairing x y := by
  have hinv (j : ZMod N) :
      (∑ k, ZMod.stdAddChar (k * j) * ZMod.dft y k) = (N : ℂ) * y j := by
    have h := ZMod.invDFT_apply (ZMod.dft y) j
    rw [LinearEquiv.symm_apply_apply] at h
    simp only [smul_eq_mul] at h
    rw [h, mul_inv_cancel_left₀ (NeZero.ne (N : ℂ))]
  unfold pairing
  conv_lhs =>
    arg 2
    ext k
    rw [ZMod.dft_apply x, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (N : ℂ) * (conj (x j) * y j) = conj (x j) * ((N : ℂ) * y j) by ring,
      ← hinv j, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_eq_mul, map_mul, AddChar.map_neg_eq_conj, starRingEnd_self_apply, mul_comm j k]
  ring

def unitaryDFT (x : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  (↑(Real.sqrt N) : ℂ)⁻¹ * ZMod.dft x k

theorem unitary_parseval (x y : ZMod N → ℂ) :
    pairing (unitaryDFT x) (unitaryDFT y) = pairing x y := by
  have hsq : (↑(Real.sqrt N) : ℂ)^2 = N := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  calc
    _ = ((↑(Real.sqrt N) : ℂ)^2)⁻¹ * pairing (ZMod.dft x) (ZMod.dft y) := by
      unfold pairing unitaryDFT
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_mul, map_inv₀, Complex.conj_ofReal, ← inv_pow]
      ring
    _ = _ := by rw [hsq, raw_parseval, inv_mul_cancel_left₀ (NeZero.ne (N : ℂ))]

variable {R : Type} [Fintype R]

def window (w : ZMod N → ℝ) (x : ZMod N → ℂ) (j : ZMod N) := (w j : ℂ) * x j

theorem window_pairing (w : R → ZMod N → ℝ) (B C : ZMod N → ℂ) :
    (∑ r, pairing (unitaryDFT (window (w r) B)) (unitaryDFT (window (w r) C))) =
    ∑ j, (↑(∑ r, w r j ^ 2) : ℂ) * (conj (B j) * C j) := by
  simp_rw [unitary_parseval]
  unfold pairing window
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_mul, Complex.conj_ofReal, Complex.ofReal_pow]
  ring

def signedTotal (w : R → ZMod N → ℝ) (B C : ZMod N → ℂ) : ℝ :=
  ∑ r, ∑ k, 2 * (conj (unitaryDFT (window (w r) B) k) *
    unitaryDFT (window (w r) C) k).re

theorem constant_coverage (w : R → ZMod N → ℝ) (B C : ZMod N → ℂ)
    (A : ℝ) (hw : ∀ j, ∑ r, w r j ^ 2 = A) :
    signedTotal w B C = 2 * A * (pairing B C).re := by
  have h := window_pairing w B C
  simp_rw [hw] at h
  rw [← Finset.mul_sum] at h
  have hr := congrArg Complex.re h
  unfold pairing at *
  simp only [Complex.re_sum, Complex.re_ofReal_mul] at hr
  unfold signedTotal
  simp_rw [← Finset.mul_sum]
  rw [hr, mul_assoc, Complex.re_sum]

theorem interference_zero (w : R → ZMod N → ℝ) (B C : ZMod N → ℂ)
    (A : ℝ) (hw : ∀ j, ∑ r, w r j ^ 2 = A) (h : (pairing B C).re = 0) :
    signedTotal w B C = 0 := by
  rw [constant_coverage w B C A hw, h, mul_zero]

theorem circular_zero (w : ZMod N → ℝ) (B C : ZMod N → ℂ)
    (h : (pairing B C).re = 0) :
    signedTotal (fun r j => w (r + j)) B C = 0 := by
  apply interference_zero _ _ _ (∑ r, w r ^ 2) _ h
  intro j
  exact Equiv.sum_comp (Equiv.addRight j) (fun r => w r ^ 2)

/-- The conductor is the additive order of a Fourier index. -/
def sector (q : ℕ) (x : ZMod N → ℂ) : ZMod N → ℂ :=
  ZMod.dft.symm (fun k => if addOrderOf k = q then ZMod.dft x k else 0)

theorem distinct_pairing (p q : ℕ) (hpq : p ≠ q) (x y : ZMod N → ℂ) :
    pairing (sector p x) (sector q y) = 0 := by
  apply (mul_eq_zero.mp (show (N : ℂ) * pairing (sector p x) (sector q y) = 0 from ?_)).resolve_left (NeZero.ne (N : ℂ))
  rw [← raw_parseval]
  unfold sector
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  unfold pairing
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : addOrderOf k = p
  · simp [h, hpq]
  · simp [h]

theorem conductor_interference (p q : ℕ) (hpq : p ≠ q) (x y : ZMod N → ℂ)
    (w : R → ZMod N → ℝ) (A : ℝ) (hw : ∀ j, ∑ r, w r j ^ 2 = A) :
    signedTotal w (sector p x) (sector q y) = 0 := by
  apply interference_zero _ _ _ A hw
  rw [distinct_pairing p q hpq, Complex.zero_re]

theorem conductor720_144 (w : ZMod 720 → ℝ) (x : ZMod 720 → ℂ) :
    signedTotal (fun r j => w (r + j)) (sector 720 x) (sector 144 x) = 0 := by
  apply circular_zero
  rw [distinct_pairing 720 144 (by decide), Complex.zero_re]

/-- The residual filter keeps orders strictly below 144. -/
def below (q : ℕ) (x : ZMod N → ℂ) : ZMod N → ℂ :=
  ZMod.dft.symm (fun k => if addOrderOf k < q then ZMod.dft x k else 0)

theorem below_pairing (q : ℕ) (x : ZMod N → ℂ) :
    pairing (below q x) (sector q x) = 0 := by
  apply (mul_eq_zero.mp (show (N : ℂ) * pairing (below q x) (sector q x) = 0 from ?_)).resolve_left (NeZero.ne (N : ℂ))
  rw [← raw_parseval]
  unfold below sector
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  unfold pairing
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : addOrderOf k = q <;> simp [h]

theorem residual144_full_grid (w : ZMod 720 → ℝ) (x : ZMod 720 → ℂ) :
    signedTotal (fun r j => w (r + j)) (below 144 x) (sector 144 x) = 0 := by
  apply circular_zero
  rw [below_pairing, Complex.zero_re]

/-- Explicit zero extension along any injection, followed by a larger unitary DFT. -/
def zeroExtend {M : ℕ} (e : ZMod N ↪ ZMod M) (x : ZMod N → ℂ) (j : ZMod M) : ℂ :=
  ∑ i, if e i = j then x i else 0

theorem extended_parseval {M : ℕ} [NeZero M] (e : ZMod N ↪ ZMod M)
    (x y : ZMod N → ℂ) :
    pairing (unitaryDFT (zeroExtend e x)) (unitaryDFT (zeroExtend e y)) = pairing x y := by
  rw [unitary_parseval]
  unfold pairing zeroExtend
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (e i)]
  · simp [e.injective.eq_iff]
  · intro j _ h
    simp [Ne.symm h]
  · simp

#print axioms below_pairing
#print axioms residual144_full_grid
#print axioms extended_parseval
#print axioms distinct_pairing
#print axioms conductor_interference
#print axioms conductor720_144
#print axioms raw_parseval
#print axioms unitary_parseval
#print axioms window_pairing
#print axioms constant_coverage
#print axioms interference_zero
#print axioms circular_zero
end FVLT.Boundary

