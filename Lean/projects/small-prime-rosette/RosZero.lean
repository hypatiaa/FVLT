import ClockFourth
import Mathlib.NumberTheory.LSeries.RiemannZeta
noncomputable section
open RosetteSmallPrime.ClockFourth Finset Complex
namespace RosZero
set_option maxHeartbeats 3000000

def center (X : ℕ) : ℂ :=
  (∑ t, clock (support X) (frequency X) (mertensCoefficient X) t) / (period X : ℂ)

theorem center_eq (X : ℕ) :
    center X = ∑ j ∈ Icc 1 X, (ArithmeticFunction.moebius j : ℂ) := by
  by_cases h : X = 0
  · subst X
    simp [center, clock, support]
  have h1 : 1 ∈ support X := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp⟩
  have hinj : Set.InjOn (frequency X) (↑(support X) : Set ℕ) := by
    by_cases hx : 8 ≤ X
    · apply (injective_on_products hx).mono
      intro d hd
      exact mem_image.mpr ⟨(d,1),mem_product.mpr ⟨hd,h1⟩, by simp⟩
    have hi : ∀ d ∈ support X, ∀ e ∈ support X, frequency X d = frequency X e → d = e := by
      interval_cases X <;> decide +kernel
    exact fun a ha b hb => hi a ha b hb
  have hz : frequency X 1 = 0 := by simp [frequency, index]
  unfold center clock
  rw [sum_comm, sum_eq_single_of_mem 1 h1]
  · simp [hz, ZMod.card, mertensCoefficient, NeZero.ne (period X)]
  · intro d hd hn
    have hd0 : frequency X d ≠ 0 := fun he => hn (hinj hd h1 (he.trans hz.symm))
    rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _)]
    simp [hd0]

theorem jump (n : ℕ) : center (n+1) - center n = (ArithmeticFunction.moebius (n+1) : ℂ) := by
  rw [center_eq, center_eq, Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1)]
  ring

def jumps : ArithmeticFunction ℂ where
  toFun n := center n - center (n-1)
  map_zero' := by simp

theorem jumps_eq : jumps = (ArithmeticFunction.moebius : ArithmeticFunction ℂ) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    change center (n+1) - center (n+1-1) = _
    simpa using jump n

theorem reconstruct (b : ArithmeticFunction ℂ) (hb : jumps * b = 1) :
    b = (ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
  rw [jumps_eq] at hb
  calc
    b = ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * ArithmeticFunction.moebius) * b := by simp
    _ = _ := by rw [mul_assoc, hb, mul_one]

theorem inverse : jumps * (ArithmeticFunction.zeta : ArithmeticFunction ℂ) = 1 := by
  rw [jumps_eq]; simp

def pen (s x : ℝ) := Complex.exp (Real.pi * (s:ℂ) * x * I)
def arrow (z : ℂ) (n : ℕ) : ℂ :=
  ((n:ℝ) ^ (-z.re) : ℝ) * pen z.im (-Real.log n / Real.pi)

theorem arrow_eq (z : ℂ) {n : ℕ} (hn : 0 < n) :
    arrow z n = (n:ℂ) ^ (-z) := by
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [arrow, pen, ofReal_cpow (by positivity)]
  push_cast
  rw [cpow_def_of_ne_zero hn', cpow_def_of_ne_zero hn', ← exp_add]
  congr 1
  conv_rhs => rw [← re_add_im z]
  field_simp
  ring

theorem from_clock (b : ArithmeticFunction ℂ) (hb : jumps * b = 1) (z : ℂ)
    {n : ℕ} (hn : 0 < n) : b n * arrow z n = 1 / (n:ℂ) ^ z := by
  rw [reconstruct b hb, arrow_eq z hn, cpow_neg, one_div]
  simp [ArithmeticFunction.zeta_apply, hn.ne']

end RosZero


