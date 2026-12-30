import Mathlib

namespace PrimeTransfer
open ArithmeticFunction Finset

-- The band is n < d ≤ sqrt(3)n with n=100t.
def band (t d : ℕ) : Prop := 100*t < d ∧ d^2 ≤ 3*(100*t)^2

theorem unique_prime (t u p : ℕ) (hu : 25*t < u) (hp : Nat.Prime p)
    (h5 : 5 ≤ p) (h : band t (p*u)) : p = 5 := by
  have h7 : p < 7 := by
    by_contra! he
    have hbig : 175*t < p*u := by
      have := Nat.mul_le_mul_right u he
      omega
    have hs := Nat.pow_le_pow_left hbig.le 2
    have ht : 0 < t := by
      by_contra! hz
      have hzero := h.2
      rw [show t = 0 by omega] at hzero
      nlinarith
    nlinarith [h.2, Nat.mul_pos ht ht]
  have h6 : p ≠ 6 := by
    intro he
    subst p
    exact (by decide : ¬ Nat.Prime 6) hp
  omega

theorem inside (t u e : ℕ) (hu : 25*t < u ∧ u ≤ 26*t)
    (he : 125*t < e ∧ e ≤ 130*t) :
    band t (5*u) ∧ band t e ∧
      3*(100*t)^2 < 2*(5*u)*e ∧ 2*(5*u)*e ≤ 4*(100*t)^2 := by
  have ht : 0 < t := by omega
  have h1 : 125*t < 5*u := by omega
  have h2 : 5*u ≤ 130*t := by omega
  have h3 := Nat.pow_le_pow_left h2 2
  have h4 := Nat.pow_le_pow_left he.2 2
  have h5 := Nat.mul_le_mul h1.le he.1.le
  have h6 := Nat.mul_le_mul h2 he.2
  unfold band
  refine ⟨⟨by omega, ?_⟩,⟨by omega, ?_⟩,?_,?_⟩ <;> nlinarith [Nat.mul_pos ht ht]

theorem signed_factor {u : ℕ} (hu : Squarefree u) (h : Squarefree (5*u)) :
    moebius (5*u) = -moebius u := by
  rw [moebius_apply_of_squarefree h, ← liouville_apply h.ne_zero, liouville_apply_mul,
      liouville_apply hu.ne_zero, ← moebius_apply_of_squarefree hu]
  have h5 : liouville 5 = -1 := by
    rw [liouville_apply (by decide),cardFactors_apply_prime (by decide : Nat.Prime 5)]
    norm_num
  rw [h5,neg_one_mul]

theorem signed_block (U E : Finset ℕ) (h : ∀ u ∈ U, Squarefree u ∧ Squarefree (5*u)) :
    (∑ u ∈ U, ∑ e ∈ E, moebius (5*u) * moebius e) =
     -(∑ u ∈ U, moebius u) * (∑ e ∈ E, moebius e) := by
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  rw [signed_factor (h u hu).1 (h u hu).2, Finset.mul_sum, ← Finset.sum_neg_distrib]
  simp

theorem absolute_block (U E : Finset ℕ) (h : ∀ u ∈ U, Squarefree (5*u))
    (g : ∀ e ∈ E, Squarefree e) :
    (∑ u ∈ U, ∑ e ∈ E, |moebius (5*u) * moebius e|) = (U.card:ℤ) * E.card := by
  calc
    _ = ∑ _u ∈ U, ∑ _e ∈ E, (1:ℤ) := by
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun e he => ?_
      rw [abs_mul,abs_moebius_eq_one_of_squarefree (h u hu),
          abs_moebius_eq_one_of_squarefree (g e he), mul_one]
    _ = _ := by simp

-- A symmetric Gram kernel would have nonnegative value on the difference.
theorem obstruction (a b : ℝ) (h : ∀ x y : ℝ, 0 ≤ a*x^2 + 2*b*x*y + a*y^2) :
    b ≤ a := by
  linarith [h 1 (-1)]

-- Dimension comparison with a shared main amount.
theorem subtract (D r A L I m R : ℝ) (hr : r ≤ D) (ha : 0 ≤ A+L)
    (h : D*(A-3*L) ≤ r*(A-m*R+L)+2*D*I) :
    r*m*R ≤ 4*D*L+2*D*I := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) ha]

theorem uniform_loss (D r A L I m R : ℝ) (hr : r ≤ D) (hs : D ≤ 2*r)
    (hp : 0 < r) (ha : 0 ≤ A+L) (hl : 0 ≤ L) (hi : 0 ≤ I)
    (h : D*(A-3*L) ≤ r*(A-m*R+L)+2*D*I) :
    m*R ≤ 8*L+4*I := by
  apply le_of_mul_le_mul_left _ hp
  nlinarith [subtract D r A L I m R hr ha h, mul_le_mul_of_nonneg_right hs hl,
    mul_le_mul_of_nonneg_right hs hi]

-- The unconstrained quadratic form merely changes coordinates under a sign switch.
def quad {ι : Type} [Fintype ι] (K : ι → ι → ℤ) (x : ι → ℤ) :=
  ∑ i, ∑ j, K i j * x i * x j

theorem twist {ι : Type} [Fintype ι] (K : ι → ι → ℤ) (s x : ι → ℤ) :
    quad (fun i j => s i * K i j * s j) x = quad K (fun i => s i * x i) := by
  unfold quad
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem same_range {ι : Type} [Fintype ι] (K : ι → ι → ℤ) (s : ι → ℤ)
    (h : ∀ i, s i ^ 2 = 1) :
    Set.range (quad (fun i j => s i * K i j * s j)) = Set.range (quad K) := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_, (twist K s x).symm⟩
  · rintro ⟨x,rfl⟩
    refine ⟨fun i => s i * x i, ?_⟩
    rw [twist]
    have he : (fun i => s i * (s i * x i)) = x := by
      funext i
      rw [← mul_assoc, ← sq, h i, one_mul]
    rw [he]

theorem two_sided (D r A L I m R : ℝ) (hr : r ≤ D) (hs : D ≤ 2*r)
    (hp : 0 < r) (ha : 0 ≤ A+L) (hl : 0 ≤ L) (hi : 0 ≤ I) (hm : 0 ≤ m)
    (h : ∀ z ∈ ({R,-R} : Set ℝ), D*(A-3*L) ≤ r*(A-m*z+L)+2*D*I) :
    m*|R| ≤ 8*L+4*I := by
  rw [← abs_of_nonneg hm, ← abs_mul, abs_le]
  have a := uniform_loss D r A L I m R hr hs hp ha hl hi (h R (by simp))
  have b := uniform_loss D r A L I m (-R) hr hs hp ha hl hi (h (-R) (by simp))
  constructor <;> linarith

end PrimeTransfer

#print axioms PrimeTransfer.unique_prime
#print axioms PrimeTransfer.inside
#print axioms PrimeTransfer.signed_factor
#print axioms PrimeTransfer.signed_block
#print axioms PrimeTransfer.absolute_block
#print axioms PrimeTransfer.obstruction
#print axioms PrimeTransfer.subtract
#print axioms PrimeTransfer.uniform_loss
#print axioms PrimeTransfer.twist
#print axioms PrimeTransfer.same_range
#print axioms PrimeTransfer.two_sided
