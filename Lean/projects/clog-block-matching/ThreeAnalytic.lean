import OddModThree
import Mathlib.NumberTheory.LSeries.Nonvanishing

namespace AtlasLog
open Finset ArithmeticFunction Ratioque.CrystalBridge
open scoped ArithmeticFunction.Moebius
noncomputable section

theorem chi3_ne_principal : chi3 ≠ 1 := by
  intro eqv
  have h := congrArg (fun χ : DirichletCharacter ℂ 3 => χ 2) eqv
  have unit : IsUnit (2:ZMod 3) := by decide
  simp only [MulChar.one_apply unit] at h
  change (weight3 2:ℂ) = 1 at h
  rw [show weight3 2 = -1 by decide] at h
  norm_num at h

theorem three_nonzero_on_one {s : ℂ} (hs : 1 ≤ s.re) :
    DirichletCharacter.LFunction chi3 s ≠ 0 :=
  chi3.LFunction_ne_zero_of_one_le_re (Or.inl chi3_ne_principal) hs

/-- Fixed-height control. No rate of growth in the height is asserted. -/
theorem three_compact_reciprocal (K : Set ℂ) (hk : IsCompact K)
    (right : ∀ s ∈ K, 1 ≤ Complex.re s) :
    ∃ C : ℝ, ∀ s ∈ K, ‖(DirichletCharacter.LFunction chi3 s)⁻¹‖ ≤ C := by
  have cont : ContinuousOn (fun s => ‖(DirichletCharacter.LFunction chi3 s)⁻¹‖) K := by
    intro s hs
    exact (((chi3.differentiableAt_LFunction s (Or.inr chi3_ne_principal)).continuousAt.inv₀
      (three_nonzero_on_one (right s hs))).norm).continuousWithinAt
  obtain ⟨C,h⟩ := hk.bddAbove_image cont
  exact ⟨C, fun s hs => h (Set.mem_image_of_mem _ hs)⟩

/-- An additive-frequency version of the precise missing numerator. -/
def cubicSum (z : ℂ) (y : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊y⌋₊, (μ n : ℂ) * z^n

private theorem cube_reduce (z : ℂ) (h : z^3=1) (n : ℕ) : z^n = z^(n%3) := by
  calc z^n = z^(n%3+3*(n/3)) := by rw [Nat.mod_add_div]
       _ = _ := by rw [pow_add,pow_mul,h,one_pow,mul_one]

private theorem cube_row (z : ℂ) (h : z^3=1) (n : ℕ) :
    z^n-(z^2)^n = (z-z^2)*chi3 n := by
  have h2 : (z^2)^3=1 := by calc
    (z^2)^3 = (z^3)^2 := by ring
    _ = 1 := by rw [h]; norm_num
  rw [cube_reduce z h n,cube_reduce (z^2) h2 n]
  change _ = _ * (weight3 (n:ZMod 3):ℂ)
  have castmod : (n:ZMod 3) = ((n%3:ℕ):ZMod 3) := by simp
  rw [castmod]
  have k := Nat.mod_lt n (by decide : 0<3)
  generalize n%3=j at k ⊢
  interval_cases j
  · norm_num [show weight3 0=0 by decide]
  · norm_num [show weight3 1=1 by decide]
  · norm_num [show weight3 2= -1 by decide]
    linear_combination z*h

theorem full_three_cubic_contrast (z : ℂ) (hz : z^3=1) (y : ℝ) :
    cubicSum z y - cubicSum (z^2) y = (z-z^2)*twistedMertens chi3 y := by
  unfold cubicSum twistedMertens
  rw [←sum_sub_distrib,mul_sum]
  apply sum_congr rfl; intro n _
  rw [←mul_sub,cube_row z hz n]; unfold twistedCoeff; ring

/-- Integer-cutoff instance of Green and Tao, Proposition 3.1, with q=3 and A=21.
The implied factor depending on the fixed modulus is absorbed into B. -/
def ThreeIntegerEstimate : Prop := ∃ B : ℝ, 0 < B ∧ ∃ K : ℕ, ∀ n ≥ K,
    ‖twistedMertens chi3 (n:ℝ)‖ ≤ B*n/(Real.log n)^21

theorem odd21_of_three_integer_estimate (H : ThreeIntegerEstimate) : Twist21 (mode 1) := by
  apply odd_mod_three_iff_full.mpr
  obtain ⟨B,b,K,h⟩ := H
  refine ⟨2^21*B,by positivity,max 4 (K:ℝ),?_⟩
  intro y hy
  let n := ⌊y⌋₊
  have y4 := (le_max_left (4:ℝ) _).trans hy
  have nk : K ≤ n := Nat.le_floor ((le_max_right (4:ℝ) _).trans hy)
  have nf : (n:ℝ) ≤ y := Nat.floor_le (by linarith)
  have succ : y < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have ng : 1 < (n:ℝ) := by linarith
  have ns : y ≤ (n:ℝ)^2 := by nlinarith
  have ly := Real.log_pos (by linarith : 1<y)
  have ln := Real.log_pos ng
  have ml := Real.log_le_log (by linarith : 0<y) ns
  rw [Real.log_pow] at ml
  have pw := pow_le_pow_left₀ ly.le ml 21
  push_cast at pw
  rw [mul_pow] at pw
  have eqv : twistedMertens chi3 y = twistedMertens chi3 (n:ℝ) := by simp [twistedMertens,n]
  rw [eqv]; apply (h n nk).trans
  apply (div_le_div_iff₀ (pow_pos ln _) (pow_pos ly _)).mpr
  calc B*n * (Real.log y)^21 ≤ B*n * (2^21*(Real.log n)^21) :=
         mul_le_mul_of_nonneg_left pw (by positivity)
       _ ≤ B*y * (2^21*(Real.log n)^21) :=
         mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left nf b.le) (by positivity)
       _ = _ := by ring

end
end AtlasLog
