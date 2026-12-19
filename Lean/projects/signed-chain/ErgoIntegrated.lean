import ChainGram

/-!
# Two bounds on the signed chain quantity

This module is a self-contained algebraic formalization of the comparison in
`CHAIN_CORRELATION.md`.  It deliberately does not import RH/GRH results.
The definitions of `dot`, `det`, and `wedge` mirror `ChainGram.lean`.
-/

noncomputable section

namespace FVLT.ErgoBounds

def dot (n : ℕ) (f g : ℕ → ℝ) : ℝ := ∑ t ∈ Finset.range n, f t * g t

def det (n : ℕ) (f k : ℕ → ℝ) : ℝ :=
  dot n f f * dot n k k - (dot n f k) ^ 2

def wedge (f k : ℕ → ℝ) (i j : ℕ) : ℝ := f i * k j - f j * k i

/-- The signed Gram residual after removing the `K`-parallel component. -/
def signedResidual (n : ℕ) (a l k : ℕ → ℝ) : ℝ :=
  dot n k k * dot n a l - dot n a k * dot n l k

/-- The amplitude/common-term part of the signed estimate. -/
def amplitude (n : ℕ) (a l k : ℕ → ℝ) : ℝ :=
  dot n a k * (dot n l k - dot n k k) / dot n k k

/-- The signed Gram upper bound.  Both this and `cauchyUpper` contain `-A·K`. -/
def signedUpper (n : ℕ) (a l k : ℕ → ℝ) : ℝ :=
  -dot n a k +
    (dot n a k * dot n l k + Real.sqrt (det n a k * det n l k)) / dot n k k

/-- The direct Cauchy upper bound on `A·L`, shifted by the common `-A·K`. -/
def cauchyUpper (n : ℕ) (a l k : ℕ → ℝ) : ℝ :=
  -dot n a k + Real.sqrt (dot n a a * dot n l l)

lemma dot_sub (n : ℕ) (a l k : ℕ → ℝ) :
    dot n a (fun t => l t - k t) = dot n a l - dot n a k := by
  simp only [dot, mul_sub, Finset.sum_sub_distrib]

lemma wedge_sum (n : ℕ) (a l k : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        wedge a k i j * wedge l k i j) =
      2 * (dot n k k * dot n a l - dot n a k * dot n l k) := by
  have e (i j : ℕ) :
      wedge a k i j * wedge l k i j =
      (a i * l i) * (k j * k j) + (k i * k i) * (a j * l j) -
      (a i * k i) * (l j * k j) - (l i * k i) * (a j * k j) := by
    unfold wedge
    ring
  simp_rw [e]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, dot]
  ring

lemma wedge_sq_sum (n : ℕ) (f k : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, wedge f k i j ^ 2) =
      2 * det n f k := by
  have h := wedge_sum n f f k
  simp only [sq]
  rw [h]
  unfold det
  ring

lemma det_nonneg (n : ℕ) (f k : ℕ → ℝ) : 0 ≤ det n f k := by
  have h := wedge_sq_sum n f k
  have hs : 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, wedge f k i j ^ 2 := by
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    exact sq_nonneg _
  linarith

lemma residual_sq_bound (n : ℕ) (a l k : ℕ → ℝ) :
    signedResidual n a l k ^ 2 ≤ det n a k * det n l k := by
  let S := Finset.range n
  let u := fun ij : ℕ × ℕ => wedge a k ij.1 ij.2
  let v := fun ij : ℕ × ℕ => wedge l k ij.1 ij.2
  have h := Finset.sum_mul_sq_le_sq_mul_sq (S ×ˢ S) u v
  simp only [S, u, v, Finset.sum_product] at h
  have hu : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, wedge a k i j ^ 2) =
      2 * det n a k := wedge_sq_sum n a k
  have hv : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, wedge l k i j ^ 2) =
      2 * det n l k := wedge_sq_sum n l k
  have hw : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      wedge a k i j * wedge l k i j) = 2 * signedResidual n a l k := by
    rw [wedge_sum]
    rfl
  rw [hu, hv, hw] at h
  nlinarith

lemma residual_abs_bound (n : ℕ) (a l k : ℕ → ℝ) :
    |signedResidual n a l k| ≤ Real.sqrt (det n a k * det n l k) := by
  have h := Real.sqrt_le_sqrt (residual_sq_bound n a l k)
  rw [Real.sqrt_sq_eq_abs] at h
  exact h

lemma signed_identity (n : ℕ) (a l k : ℕ → ℝ) :
    dot n k k * dot n a (fun t => l t - k t) =
      dot n a k * (dot n l k - dot n k k) + signedResidual n a l k := by
  rw [dot_sub]
  unfold signedResidual
  ring

lemma signed_residual_abs (n : ℕ) (a l k : ℕ → ℝ) :
    |dot n k k * dot n a (fun t => l t - k t) -
        dot n a k * (dot n l k - dot n k k)| ≤
      Real.sqrt (det n a k * det n l k) := by
  have h := signed_identity n a l k
  have e : dot n k k * dot n a (fun t => l t - k t) -
      dot n a k * (dot n l k - dot n k k) = signedResidual n a l k := by
    linarith
  rw [e]
  exact residual_abs_bound n a l k

/-- The normalized upper signed estimate.  The unnormalized identity and the
square/absolute residual bounds above need no nondegeneracy hypothesis. -/
lemma signed_upper (n : ℕ) (a l k : ℕ → ℝ) (hQ : 0 < dot n k k) :
    dot n a (fun t => l t - k t) ≤ signedUpper n a l k := by
  let q := dot n k k
  let ak := dot n a k
  let lk := dot n l k
  let r := Real.sqrt (det n a k * det n l k)
  have hc : signedResidual n a l k ≤ r := by
    exact (abs_le.mp (residual_abs_bound n a l k)).2
  have hid := signed_identity n a l k
  have hmul : q * dot n a (fun t => l t - k t) ≤ ak * (lk - q) + r := by
    dsimp [q, ak, lk] at *
    linarith
  have hdiv : dot n a (fun t => l t - k t) ≤ (ak * (lk - q) + r) / q := by
    apply (le_div_iff₀ hQ).2
    nlinarith
  have heq : (ak * (lk - q) + r) / q = -ak + (ak * lk + r) / q := by
    have hne : q ≠ 0 := ne_of_gt hQ
    field_simp
    ring
  rw [heq] at hdiv
  exact hdiv

lemma signed_lower (n : ℕ) (a l k : ℕ → ℝ) (hQ : 0 < dot n k k) :
    -dot n a k + (dot n a k * dot n l k -
        Real.sqrt (det n a k * det n l k)) / dot n k k ≤
      dot n a (fun t => l t - k t) := by
  let q := dot n k k
  let ak := dot n a k
  let lk := dot n l k
  let r := Real.sqrt (det n a k * det n l k)
  have hc : -r ≤ signedResidual n a l k := by
    exact (abs_le.mp (residual_abs_bound n a l k)).1
  have hid := signed_identity n a l k
  have hmul : ak * (lk - q) - r ≤ q * dot n a (fun t => l t - k t) := by
    dsimp [q, ak, lk] at *
    linarith
  have hdiv : (ak * (lk - q) - r) / q ≤ dot n a (fun t => l t - k t) := by
    apply (div_le_iff₀ hQ).2
    nlinarith
  have heq : (ak * (lk - q) - r) / q = -ak + (ak * lk - r) / q := by
    have hne : q ≠ 0 := ne_of_gt hQ
    field_simp
    ring
  rw [heq] at hdiv
  exact hdiv

lemma signedUpper_eq_amplitude (n : ℕ) (a l k : ℕ → ℝ) (hQ : 0 < dot n k k) :
    signedUpper n a l k =
      amplitude n a l k + Real.sqrt (det n a k * det n l k) / dot n k k := by
  unfold signedUpper amplitude
  field_simp [ne_of_gt hQ]
  ring

lemma dot_le_cauchy (n : ℕ) (f g : ℕ → ℝ) :
    dot n f g ≤ Real.sqrt (dot n f f * dot n g g) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) f g
  have h' : dot n f g ^ 2 ≤ dot n f f * dot n g g := by
    simpa only [dot, sq] using h
  have hs := Real.sqrt_le_sqrt h'
  rw [Real.sqrt_sq_eq_abs] at hs
  exact (le_abs_self _).trans hs

lemma abs_dot_le_cauchy (n : ℕ) (f g : ℕ → ℝ) :
    |dot n f g| ≤ Real.sqrt (dot n f f * dot n g g) := by
  have h₁ := dot_le_cauchy n f g
  have h₂ := dot_le_cauchy n (fun t => -f t) g
  have hneg : dot n (fun t => -f t) g = -dot n f g := by
    simp only [dot, neg_mul, Finset.sum_neg_distrib]
  have hself : dot n (fun t => -f t) (fun t => -f t) = dot n f f := by
    simp only [dot, neg_mul, mul_neg, neg_neg]
  rw [hneg, hself] at h₂
  exact abs_le.mpr ⟨by linarith, h₁⟩

/-- The trivial direct Cauchy estimate on the signed chain quantity. -/
lemma direct_trivial_bound (n : ℕ) (a l k : ℕ → ℝ) :
    |dot n a (fun t => l t - k t)| ≤
      Real.sqrt (dot n a a * dot n (fun t => l t - k t) (fun t => l t - k t)) := by
  exact abs_dot_le_cauchy n a (fun t => l t - k t)

lemma cauchy_upper (n : ℕ) (a l k : ℕ → ℝ) :
    dot n a (fun t => l t - k t) ≤ cauchyUpper n a l k := by
  have h := dot_le_cauchy n a l
  rw [dot_sub]
  unfold cauchyUpper
  linarith

/-- Subtracting the two upper bounds cancels their common `-A·K` term. -/
lemma common_term_cancelled (n : ℕ) (a l k : ℕ → ℝ) :
    signedUpper n a l k - cauchyUpper n a l k =
      (dot n a k * dot n l k + Real.sqrt (det n a k * det n l k)) / dot n k k -
        Real.sqrt (dot n a a * dot n l l) := by
  unfold signedUpper cauchyUpper
  ring

lemma signed_le_cauchy_of_cost (n : ℕ) (a l k : ℕ → ℝ) (hQ : 0 < dot n k k)
    (h : dot n a k * dot n l k + Real.sqrt (det n a k * det n l k) ≤
      dot n k k * Real.sqrt (dot n a a * dot n l l)) :
    signedUpper n a l k ≤ cauchyUpper n a l k := by
  have hdiv : (dot n a k * dot n l k +
      Real.sqrt (det n a k * det n l k)) / dot n k k ≤
        Real.sqrt (dot n a a * dot n l l) := by
    apply (div_le_iff₀ hQ).2
    nlinarith
  unfold signedUpper cauchyUpper
  linarith

/-- If a larger argument contributes an additive cost `C`, both scalar bounds
carry exactly that same cost.  In `scale_bound`, `C` is the boundary/scale
expression `B₀²-Bₙ²-E/8+2n(h/x)²`. -/
lemma bounds_with_common_cost (n : ℕ) (a l k : ℕ → ℝ) (J C : ℝ)
    (hQ : 0 < dot n k k)
    (hscale : J ≤ dot n a (fun t => l t - k t) + C) :
    J ≤ signedUpper n a l k + C ∧ J ≤ cauchyUpper n a l k + C := by
  have hs := signed_upper n a l k hQ
  have hc := cauchy_upper n a l k
  constructor <;> linarith

lemma common_cost_cancelled (n : ℕ) (a l k : ℕ → ℝ) (C : ℝ) :
    (signedUpper n a l k + C) - (cauchyUpper n a l k + C) =
      signedUpper n a l k - cauchyUpper n a l k := by
  ring

end FVLT.ErgoBounds
