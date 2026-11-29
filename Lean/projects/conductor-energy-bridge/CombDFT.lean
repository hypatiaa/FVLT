import OrdDvd
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section

namespace Ratioque.ConductorBridge

open RHConnections

private def phase (L k s : ℕ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I) * ((k * s : ℕ) : ℂ) / (L : ℂ))

private theorem sum_multiples (a n : ℕ) (ha : 0 < a) (f : ℕ → ℂ) :
    (∑ s ∈ (Finset.range (a * n)).filter (a ∣ ·), f s) =
      ∑ u ∈ Finset.range n, f (a * u) := by
  symm
  apply Finset.sum_bij' (fun u _ => a * u) (fun s _ => s / a)
  · intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hu) ha), dvd_mul_right a u⟩
  · intro s hs
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul ha).mpr
    simpa [Nat.mul_comm] using Finset.mem_range.mp (Finset.mem_filter.mp hs).1
  · intro u _
    simp [ha.ne']
  · intro s hs
    rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hs).2]
  · intros
    rfl

private theorem cyclic_sum (n k : ℕ) (hn : 0 < n) :
    ∑ u ∈ Finset.range n, phase n k u = if n ∣ k then (n : ℂ) else 0 := by
  let z : ℂ := (Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)))⁻¹
  have hz : IsPrimitiveRoot z n := (Complex.isPrimitiveRoot_exp n hn.ne').inv
  have hphase (u : ℕ) : phase n k u = (z ^ k) ^ u := by
    rw [← pow_mul]
    simp only [z, ← Complex.exp_neg, ← Complex.exp_nat_mul, phase]
    congr 1
    push_cast
    ring
  simp_rw [hphase]
  by_cases h : n ∣ k
  · simp [h, (hz.pow_eq_one_iff_dvd k).mpr h]
  · simp only [h, ↓reduceIte]
    have hk : z ^ k ≠ 1 := fun he => h ((hz.pow_eq_one_iff_dvd k).mp he)
    have hkn : (z ^ k) ^ n = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    have hprod : (∑ u ∈ Finset.range n, (z ^ k) ^ u) * (z ^ k - 1) = 0 := by
      rw [geom_sum_mul, hkn, sub_self]
    exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hk)

private theorem single_comb (L a k : ℕ) (hL : 0 < L) (had : a ∣ L) :
    (∑ s ∈ Finset.range L, if a ∣ s then phase L k s else 0) =
      if L / a ∣ k then ((L / a : ℕ) : ℂ) else 0 := by
  have ha := Nat.pos_of_dvd_of_pos had hL
  have hn := Nat.div_pos (Nat.le_of_dvd hL had) ha
  have ham : a * (L / a) = L := Nat.mul_div_cancel' had
  rw [← Finset.sum_filter]
  rw [show Finset.range L = Finset.range (a * (L/a)) from congrArg Finset.range ham.symm]
  rw [sum_multiples _ _ ha]
  convert cyclic_sum (L/a) k hn using 1
  apply Finset.sum_congr rfl
  intro u _
  unfold phase
  congr 1
  have hc : (a : ℂ) * ((L / a : ℕ) : ℂ) = (L : ℂ) := by exact_mod_cast ham
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hn0 : ((L / a : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  rw [← hc]
  field_simp

private theorem rect_comb (L a k₁ k₂ : ℕ) (hL : 0 < L) (had : a ∣ L) :
    (∑ s ∈ Finset.range L, ∑ t ∈ Finset.range L,
      (if a ∣ s ∧ a ∣ t then (1 : ℂ) else 0) *
        Complex.exp (-(2 * Real.pi * Complex.I) * ((k₁*s + k₂*t : ℕ) : ℂ) / (L : ℂ))) =
      if ord2 L k₁ k₂ ∣ a then ((L/a : ℕ) : ℂ) ^ 2 else 0 := by
  have hsplit (s t : ℕ) :
      (if a ∣ s ∧ a ∣ t then (1 : ℂ) else 0) *
        Complex.exp (-(2 * Real.pi * Complex.I) * ((k₁*s + k₂*t : ℕ) : ℂ) / (L : ℂ)) =
        (if a ∣ s then phase L k₁ s else 0) * (if a ∣ t then phase L k₂ t else 0) := by
    by_cases hs : a ∣ s <;> by_cases ht : a ∣ t <;> simp [hs, ht, phase]
    rw [← Complex.exp_add]
    congr 1
    ring
  simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [single_comb L a k₁ hL had, single_comb L a k₂ hL had]
  simp only [ord2, Nat.lcm_dvd_iff, ordZ_dvd_iff L k₁ a hL had, ordZ_dvd_iff L k₂ a hL had]
  by_cases h₁ : L / a ∣ k₁ <;> by_cases h₂ : L / a ∣ k₂ <;> simp [h₁, h₂, pow_two]

/-- The Fourier coefficients of the Mertens comb on the two-dimensional torus. -/
theorem comb_dft (B X L k₁ k₂ : ℕ) (hL : 0 < L)
    (hdiv : ∀ a ∈ Finset.Icc 1 X, a ∣ L) :
    dft2 L (mertensComb B X L) k₁ k₂ =
      (L : ℂ) * ∑ a ∈ (Finset.Icc 1 X).filter
        (fun a => Nat.Coprime a B ∧ ord2 L k₁ k₂ ∣ a),
        ((ArithmeticFourierInversion.M (X/a) : ℝ) : ℂ) / a := by
  let A := (Finset.Icc 1 X).filter (fun a => Nat.Coprime a B)
  let m (a : ℕ) : ℂ := ((ArithmeticFourierInversion.M (X/a) : ℝ) : ℂ)
  let e (s t : ℕ) : ℂ :=
    Complex.exp (-(2 * Real.pi * Complex.I) * ((k₁*s + k₂*t : ℕ) : ℂ) / (L : ℂ))
  let ind (a s t : ℕ) : ℂ := if a ∣ s ∧ a ∣ t then 1 else 0
  let c (a : ℕ) : ℂ := (L : ℂ)⁻¹ * ((a : ℂ) * m a)
  have hf (s t : ℕ) : mertensComb B X L s t * e s t =
      ∑ a ∈ A, c a * (ind a s t * e s t) := by
    change ((L : ℂ)⁻¹ * ∑ a ∈ A, (a : ℂ) * m a * ind a s t) * e s t = _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    dsimp only [c]
    ring
  change (∑ s ∈ Finset.range L, ∑ t ∈ Finset.range L, mertensComb B X L s t * e s t) = _
  simp_rw [hf]
  conv_lhs =>
    arg 2
    ext s
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hfilter : (Finset.Icc 1 X).filter (fun a => Nat.Coprime a B ∧ ord2 L k₁ k₂ ∣ a) =
      A.filter (fun a => ord2 L k₁ k₂ ∣ a) := by simp only [A, Finset.filter_filter]
  rw [hfilter]
  conv_rhs => rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have ham := (Finset.mem_filter.mp ha).1
  have had := hdiv a ham
  have hpos := (Finset.mem_Icc.mp ham).1
  have hLa : ((L / a : ℕ) : ℂ) * (a : ℂ) = (L : ℂ) := by
    exact_mod_cast Nat.div_mul_cancel had
  rw [show (∑ s ∈ Finset.range L, ∑ t ∈ Finset.range L, ind a s t * e s t) =
    if ord2 L k₁ k₂ ∣ a then ((L/a : ℕ) : ℂ) ^ 2 else 0 from rect_comb L a k₁ k₂ hL had]
  by_cases hd : ord2 L k₁ k₂ ∣ a
  · simp only [hd, ↓reduceIte, c, m]
    have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hpos
    have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    rw [(eq_div_iff ha0).mpr hLa]
    field_simp
  · simp [hd]

end Ratioque.ConductorBridge
