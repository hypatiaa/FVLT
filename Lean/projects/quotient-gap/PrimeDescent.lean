import GainBand

namespace PrimeDescent

theorem rescale (a b x p : ℝ) (hp : 0 < p) :
    (3*(p*x)^2 < 2*(p*a)*(p*b) ∧ 2*(p*a)*(p*b) ≤ 4*(p*x)^2) ↔
    (3*x^2 < 2*a*b ∧ 2*a*b ≤ 4*x^2) := by
  have h := sq_pos_of_pos hp
  rw [show 3*(p*x)^2 = p^2*(3*x^2) by ring,
      show 2*(p*a)*(p*b) = p^2*(2*a*b) by ring,
      show 4*(p*x)^2 = p^2*(4*x^2) by ring,
      mul_lt_mul_iff_right₀ h, mul_le_mul_iff_right₀ h]

theorem unique (p q a x : ℝ) (h : 0 < x)
    (hp : 2*x < p^2) (hq : 2*x < q^2) (ha : a^2 ≤ 3*x^2) :
    ¬ (p*q)^2 ≤ a^2 := by
  have e := mul_lt_mul_of_pos_right hp (show 0 < q^2 by linarith)
  have f := mul_lt_mul_of_pos_left hq (show 0 < 2*x by linarith)
  nlinarith [sq_pos_of_pos h]

theorem reverse (u v k : ℤ) : (-u)*(-v)*k = u*v*k := by ring

theorem defect (outside inherited fresh : ℤ) :
    outside + inherited = outside + (inherited-fresh) + fresh := by ring

theorem weight (L A B u v : ℝ) (hl : 0 < L)
    (ha : L/2*u ≤ A) (hb : 3*L/4*v ≤ B)
    (a : A ≤ L/4+L/100) (b : B ≤ L/4+L/100) :
    u+v ≤ 9/10 := by
  apply le_of_mul_le_mul_left _ hl
  linarith

theorem step {α : Type} (I : Finset α) (w y : α → ℝ) (x r C : ℝ)
    (hc : 0 ≤ C) (hw : ∀ i ∈ I, 0 ≤ w i) (hs : ∑ i ∈ I, w i ≤ 9/10)
    (h : x = r + ∑ i ∈ I, w i*y i) (hr : |r| ≤ C/10)
    (hy : ∀ i ∈ I, |y i| ≤ C) : |x| ≤ C := by
  have m : |∑ i ∈ I, w i*y i| ≤ (9/10)*C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs hc)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [abs_mul, abs_of_nonneg (hw i hi)]
    exact mul_le_mul_of_nonneg_left (hy i hi) (hw i hi)
  rw [h]
  exact (abs_add_le _ _).trans (by linarith)

theorem descent {X α : Type} (height : X → ℕ) (I : X → Finset α)
    (child : X → α → X) (w : X → α → ℝ) (F R : X → ℝ) (C : ℝ)
    (hc : 0 ≤ C) (hw : ∀ x i, i ∈ I x → 0 ≤ w x i)
    (hs : ∀ x, ∑ i ∈ I x, w x i ≤ 9/10)
    (hd : ∀ x i, i ∈ I x → height (child x i) < height x)
    (he : ∀ x, F x = R x + ∑ i ∈ I x, w x i*F (child x i))
    (hr : ∀ x, |R x| ≤ C/10) (x : X) : |F x| ≤ C := by
  induction x using (measure height).wf.induction with
  | h x ih =>
    exact step (I x) (w x) (fun i => F (child x i)) (F x) (R x) C hc
      (hw x) (hs x) (he x) (hr x) (fun i hi => ih (child x i) (hd x i hi))

theorem closeBand (W core band n B : ℝ) (h : W = core+band)
    (ha : |band| ≤ 18*n) (hb : |core| ≤ B) : |W| ≤ B+18*n :=
  by exact GainBand.transfer W core band n B h ha hb

end PrimeDescent
#print axioms PrimeDescent.rescale
#print axioms PrimeDescent.unique
#print axioms PrimeDescent.reverse
#print axioms PrimeDescent.defect
#print axioms PrimeDescent.weight
#print axioms PrimeDescent.step
#print axioms PrimeDescent.descent
#print axioms PrimeDescent.closeBand
