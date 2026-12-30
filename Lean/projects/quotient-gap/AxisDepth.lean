import FourierHelix
import ThreeToothVernierBridge

noncomputable section
namespace AxisDepth
open FourierHelix Ratioque.VernierBridge

def row (q : ℕ) : ℂ := leftToothRowSum q + centerToothRowSum q + rightToothRowSum q

theorem readRow {q : ℕ} (hq : 1 < q) (ho : Odd q) :
    row q = 2 * (ArithmeticFunction.moebius q : ℂ) := by
  rw [row, leftToothRowSum_eq_moebius hq ho, centerToothRowSum_eq_zero hq ho,
    rightToothRowSum_eq_moebius hq ho]
  ring

theorem bandRead {N : ℕ} (χ : DirichletCharacter ℂ N) {x : ℝ} (hx : 2 ≤ x) :
    ∑ q ∈ bandSet x, χ q * row q = 2 * Ratioque.CrystalBridge.twistedV χ x := by
  rw [← threeToothEndpoint_eq_two_mul_twistedV χ hx]
  simp only [row, mul_add, Finset.sum_add_distrib, threeToothEndpoint, leftFlankBand,
    rightFlankBand, centerBand]

theorem kernelThree (u : ℝ) :
    kernel 3 u = 1 + 2 * Real.cos (Real.pi * u) := by
  norm_num [kernel, Finset.sum_range_succ, offset, Real.cos_neg]
  ring

def readAxis (h s : ℝ) : ℂ := (walk 1 0 h 1 s 3 3 - 1) / 2

theorem cosine (h s : ℝ) :
    readAxis h s = (Real.cos (Real.pi * (h*s)) : ℂ) := by
  rw [readAxis, full_comb (by norm_num : (1 : ℝ) ≠ 0), kernelThree]
  simp [phase]

theorem onAxis (h s : ℝ) : (readAxis h s).im = 0 := by
  rw [cosine]
  exact Complex.ofReal_im _

theorem atZero (h : ℝ) : readAxis h 0 = 1 := by
  rw [cosine]
  simp

theorem reflected (h s : ℝ) : readAxis (-h) s = readAxis h s := by
  rw [cosine, cosine]
  simp [Real.cos_neg]

def measure (V : Finset ℕ) (K : ℕ → ℕ → ℂ) (d : ℕ → ℝ) (s : ℝ) : ℂ :=
  ∑ a ∈ V, ∑ b ∈ V, row a * row b * K a b * readAxis (d a - d b) s

def response (V : Finset ℕ) (K : ℕ → ℕ → ℂ) (d : ℕ → ℝ) (s : ℝ) : ℂ :=
  ∑ a ∈ V, ∑ b ∈ V, (ArithmeticFunction.moebius a : ℂ) *
    (ArithmeticFunction.moebius b : ℂ) * K a b * (Real.cos (Real.pi * ((d a - d b)*s)) : ℂ)

theorem bridge (V : Finset ℕ) (hv : ∀ a ∈ V, 1 < a ∧ Odd a)
    (K : ℕ → ℕ → ℂ) (d : ℕ → ℝ) (s : ℝ) :
    measure V K d s = 4 * response V K d s := by
  unfold measure response
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  rw [readRow (hv a ha).1 (hv a ha).2, readRow (hv b hb).1 (hv b hb).2, cosine]
  ring

def strip (n a b : ℕ) : ℂ :=
  1 + if 3*n^2 < 2*a*b ∧ 2*a*b ≤ 4*n^2 then 1 else 0

def mass (V : Finset ℕ) (n : ℕ) : ℂ :=
  ∑ a ∈ V, ∑ b ∈ V, (ArithmeticFunction.moebius a : ℂ) *
    (ArithmeticFunction.moebius b : ℂ) * strip n a b

theorem recover (V : Finset ℕ) (hv : ∀ a ∈ V, 1 < a ∧ Odd a)
    (n : ℕ) (d : ℕ → ℝ) : measure V (strip n) d 0 = 4 * mass V n := by
  rw [bridge V hv]
  simp [response, mass]

theorem boundIff (V : Finset ℕ) (hv : ∀ a ∈ V, 1 < a ∧ Odd a)
    (n : ℕ) (d : ℕ → ℝ) (C : ℝ) :
    ‖measure V (strip n) d 0‖ ≤ 4*C ↔ ‖mass V n‖ ≤ C := by
  rw [recover V hv, norm_mul]
  norm_num

theorem thirdStep (h : ℕ) : readAxis (↑(h+3 : ℕ)) (2/3) = readAxis h (2/3) := by
  rw [cosine, cosine]
  rw [Nat.cast_add, Nat.cast_ofNat]
  rw [show Real.pi * (((h:ℝ)+3)*(2/3)) = Real.pi*((h:ℝ)*(2/3))+2*Real.pi by ring,
      Real.cos_add_two_pi]

theorem thirdFilter (h : ℕ) :
    1 + 2 * readAxis h (2/3) = if 3 ∣ h then (3:ℂ) else 0 := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    by_cases hm : h < 3
    · interval_cases h
      · norm_num [cosine]
      · rw [cosine, show Real.pi * ((↑(1:ℕ):ℝ)*(2/3)) = Real.pi - Real.pi / 3 by push_cast; ring,
          Real.cos_pi_sub, Real.cos_pi_div_three]
        norm_num
      · rw [cosine, show Real.pi * ((↑(2:ℕ):ℝ)*(2/3)) = Real.pi / 3 + Real.pi by push_cast; ring,
          Real.cos_add_pi, Real.cos_pi_div_three]
        norm_num
    · obtain ⟨k,rfl⟩ : ∃ k, h=k+3 := ⟨h-3, by omega⟩
      rw [thirdStep, ih k (by omega)]
      simp

theorem lagFilter (I : Finset ℕ) (c : ℕ → ℂ) :
    (∑ h ∈ I, c h) + 2*(∑ h ∈ I, c h * readAxis h (2/3)) =
      3 * ∑ h ∈ I.filter (fun h => 3 ∣ h), c h := by
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [show c h + 2*(c h * readAxis h (2/3)) = c h * (1 + 2 * readAxis h (2/3)) by ring,
    thirdFilter]
  split <;> ring

end AxisDepth

#print axioms AxisDepth.readRow
#print axioms AxisDepth.bandRead
#print axioms AxisDepth.kernelThree
#print axioms AxisDepth.cosine
#print axioms AxisDepth.onAxis
#print axioms AxisDepth.atZero
#print axioms AxisDepth.reflected
#print axioms AxisDepth.bridge
#print axioms AxisDepth.recover
#print axioms AxisDepth.boundIff
#print axioms AxisDepth.thirdStep
#print axioms AxisDepth.thirdFilter
#print axioms AxisDepth.lagFilter
