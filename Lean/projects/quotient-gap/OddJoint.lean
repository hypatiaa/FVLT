import SmallGrid

namespace OddJoint

theorem rotation (s : ℝ) :
    Real.cos (Real.pi * (-s)) = Real.cos (Real.pi * s) ∧
    Real.sin (Real.pi * (-s)) = -Real.sin (Real.pi * s) := by
  simp [Real.cos_neg, Real.sin_neg]

theorem relative (s t : ℝ) :
    Real.cos (Real.pi * (s-t)) - Real.cos (Real.pi * (s+t)) =
      2 * Real.sin (Real.pi*s) * Real.sin (Real.pi*t) := by
  rw [mul_sub, mul_add, Real.cos_sub, Real.cos_add]
  ring

theorem rowProduct {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (oa : Odd a) (ob : Odd b) :
    AxisDepth.row a * AxisDepth.row b =
      4 * (ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) := by
  rw [AxisDepth.readRow ha oa, AxisDepth.readRow hb ob]
  ring

variable {q : ℕ} [NeZero q]

theorem odd (a b : ZMod q) (ha : IsUnit a) :
    (∑ χ : DirichletCharacter ℂ q, (1 - χ (-1)) * (χ a⁻¹ * χ b)) =
    (if a = b then (q.totient : ℂ) else 0) -
    (if a = -b then (q.totient : ℂ) else 0) := by
  rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b,
      ← DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha (-b), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [show -b = (-1 : ZMod q)*b by simp, map_mul]
  ring

theorem joint (x y : ℂ) :
    (1+x)*(1+y)+(1-x)*(1-y) = 2*(1+x*y) := by ring

theorem orientation (a b c d : ℤ) :
    (a+b)*(c+d)+(a-b)*(c-d) = 2*(a*c+b*d) := by ring

theorem aligned (K : ℤ) : K + 1*K = 2*K := by ring

theorem opposed (K : ℤ) : K + (-1)*K = 0 := by ring

theorem interior (t s N : ℕ) (u : ℤ) (h : 6*(12*2^t*3^s) ≤ N) :
    SmallGrid.grid t s N + u*SmallGrid.grid t s N - 1 = -1 := by
  have hz : SmallGrid.grid t s N = 0 := by
    by_contra hn
    have := SmallGrid.outside t s N hn
    omega
  rw [hz]
  ring

theorem preserve (t s N : ℕ) (u x : ℤ) (h : 6*(12*2^t*3^s) ≤ N) :
    |x*(SmallGrid.grid t s N + u*SmallGrid.grid t s N - 1)| = |x| := by
  rw [interior t s N u h]
  simp

theorem recover {α : Type} (E : Finset α) (g K O : α → ℤ) :
    (∑ a ∈ E, g a * (K a + O a)) - (∑ a ∈ E, g a * (K a + O a - 1)) =
      ∑ a ∈ E, g a := by
  exact SmallGrid.split E g (fun a => K a + O a)

theorem negative (m : ℤ) : m^2 + m^2 - 2*2*m^2 = -2*m^2 := by ring

theorem positive (m : ℤ) : 2*m^2 + m^2 - 2*1*m^2 = m^2 := by ring

theorem bothSigns (m B u v : ℤ) (hb : 0 ≤ B) (hm : B < m)
    (hu : |u| ≤ B*m) (hv : |v| ≤ B*m) :
    m^2 + m^2 - 2*2*m^2 + u < 0 ∧ 0 < 2*m^2 + m^2 - 2*1*m^2 + v := by
  rw [negative, positive]
  have h := mul_lt_mul_of_pos_right hm (show 0 < m by omega)
  rw [abs_le] at hu hv
  constructor <;> nlinarith

theorem nonnegative {α : Type} (E : Finset α) (w a b : α → ℝ)
    (hw : ∀ i ∈ E, 0 ≤ w i) :
    0 ≤ ∑ i ∈ E, w i * (a i + b i)^2 := by
  exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)

theorem centered {α : Type} (E : Finset α) (w a b : α → ℝ) :
    (∑ i ∈ E, w i * (a i + b i)^2) - (∑ i ∈ E, w i * ((a i)^2 + (b i)^2)) =
      ∑ i ∈ E, 2 * w i * a i * b i := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem twoCaps (P M A L B : ℝ) (hp : P-A = L) (hm : M-A = -L) :
    (P ≤ A+B ∧ M ≤ A+B) ↔ |L| ≤ B := by
  rw [abs_le]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem balance (n C z : ℝ) (hn : 0 < n)
    (hu : z ≤ C*(1/(1/n)+(1/n)*n^2))
    (hl : -z ≤ C*(1/(1/n)+(1/n)*n^2)) : |z| ≤ 2*C*n := by
  have h : C*(1/(1/n)+(1/n)*n^2) = 2*C*n := by field_simp; ring
  rw [h] at hu hl
  exact abs_le.mpr ⟨by linarith, hu⟩

end OddJoint

#print axioms OddJoint.rotation
#print axioms OddJoint.relative
#print axioms OddJoint.rowProduct

#print axioms OddJoint.nonnegative
#print axioms OddJoint.centered
#print axioms OddJoint.twoCaps

#print axioms OddJoint.odd
#print axioms OddJoint.joint
#print axioms OddJoint.orientation
#print axioms OddJoint.aligned
#print axioms OddJoint.opposed
#print axioms OddJoint.interior
#print axioms OddJoint.preserve
#print axioms OddJoint.recover
#print axioms OddJoint.negative
#print axioms OddJoint.positive
#print axioms OddJoint.bothSigns
#print axioms OddJoint.balance
