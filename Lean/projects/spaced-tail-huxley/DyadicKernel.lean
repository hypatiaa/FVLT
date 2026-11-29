import Gram
import LogKernel
import Trilinear12

namespace AtlasLog.DyadicKernel
open Finset LowerEdgeTrilinear
open scoped ComplexConjugate
noncomputable section

def phase (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)

def kernel (N t : ℝ) : ℂ := ∑ n ∈ Ioc ⌊N⌋₊ ⌊2*N⌋₊, phase t n

def energy (N : ℝ) (a : ℕ → ℂ) (χ : Char12) : ℝ :=
  ∑ n ∈ Ioc ⌊N⌋₊ ⌊2*N⌋₊, ‖twist χ a n / (Real.sqrt n : ℂ)‖^2

theorem energy_eq (N : ℝ) (a : ℕ → ℂ) (χ : Char12) :
    energy N a χ = ∑ n ∈ Ioc ⌊N⌋₊ ⌊2*N⌋₊, ‖twist χ a n‖^2 / n := by
  simp only [energy, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem poly_eq (N : ℝ) (a : ℕ → ℂ) (χ : Char12) (t : ℝ) :
    poly N a χ t = ∑ n ∈ Ioc ⌊N⌋₊ ⌊2*N⌋₊,
      (twist χ a n / (Real.sqrt n : ℂ)) * phase (-t) n := by
  apply sum_congr rfl
  intro n hn
  have npos : 0 < n := (Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1
  have nz : (n : ℂ) ≠ 0 := by exact_mod_cast npos.ne'
  have hs : (Real.sqrt n : ℂ) = (n:ℂ)^(1/2:ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast
    rfl
  rw [Complex.cpow_add _ _ nz, ← hs, Complex.cpow_def_of_ne_zero nz,
    div_mul_eq_div_div, div_eq_mul_inv _ (Complex.exp _), ← Complex.exp_neg]
  unfold phase
  congr 2
  have hl : Complex.log (n:ℂ) = (Real.log n : ℂ) := by
    simp
  rw [hl]
  push_cast
  ring

theorem gram_entry (N x y : ℝ) :
    (∑ n ∈ Ioc ⌊N⌋₊ ⌊2*N⌋₊, phase (-x) n * star (phase (-y) n)) = kernel N (y-x) := by
  apply sum_congr rfl
  intro n _
  change _ * conj _ = _
  simp only [phase, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sub, map_neg]
  congr 1
  ring

theorem gram_poly (N : ℝ) (a : ℕ → ℂ) (χ : Char12) (s : Finset ℝ) (U : ℝ)
    (hU : 0 ≤ U) (large : ∀ t ∈ s, U ≤ ‖poly N a χ t‖) :
    ((s.card:ℝ)*U)^2 ≤ energy N a χ * ∑ x ∈ s, ∑ y ∈ s, ‖kernel N (y-x)‖ := by
  have h := _root_.SpacedTail.finite_amplitude_gram s (Ioc ⌊N⌋₊ ⌊2*N⌋₊)
    (fun n => twist χ a n / (Real.sqrt n : ℂ)) (fun t n => phase (-t) n) U hU
    (fun t ht => (large t ht).trans_eq (congrArg norm (poly_eq N a χ t)))
  simpa only [gram_entry, energy] using h

private theorem endpoint (N t : ℝ) (hN : 1 ≤ N) :
    ‖kernel N t‖ ≤ ‖_root_.SpacedTail.logKernel ⌊N⌋₊ t‖ + 1 := by
  let m := ⌊N⌋₊
  have hm : (m:ℝ) ≤ N := Nat.floor_le (by linarith)
  have hm' : N < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hlow : 2*m ≤ ⌊2*N⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hhigh : ⌊2*N⌋₊ < 2*m+2 := (Nat.floor_lt (by linarith)).mpr (by push_cast; linarith)
  have hex : ⌊2*N⌋₊ = 2*m ∨ ⌊2*N⌋₊ = 2*m+1 := by omega
  change ‖∑ n ∈ Ioc m ⌊2*N⌋₊, phase t n‖ ≤ ‖∑ n ∈ Ioc m (2*m), phase t n‖ + 1
  rcases hex with eqn | eqn
  · rw [eqn]; linarith
  · have hi : Ioc m (2*m+1) = insert (2*m+1) (Ioc m (2*m)) := by
      ext n
      simp only [mem_Ioc, mem_insert]
      omega
    rw [eqn, hi, sum_insert (by simp)]
    have h := norm_add_le (phase t (2*m+1)) (∑ n ∈ Ioc m (2*m), phase t n)
    have unit : ‖phase t (2*m+1)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [unit, add_comm 1] at h
    exact h

/-- Uniform bounds on the actual real-endpoint polynomial block, including
the possible additional unit-norm term above twice the integer floor. -/
theorem kernel_bounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ t : ℝ,
    (|t| ≤ N/2 → ‖kernel N t‖ ≤ C*(N/(1+|t|))) ∧
    ‖kernel N t‖ ≤ C*(N/(1+|t|) + Real.sqrt |t|) := by
  obtain ⟨A, hA, full⟩ := _root_.SpacedTail.logKernel_bound
  let C := max 50 (A+2)
  refine ⟨C, le_trans (by norm_num : (1:ℝ) ≤ 50) (le_max_left ..), ?_⟩
  intro N hN t
  let m := ⌊N⌋₊
  have mpos : 1 ≤ m := Nat.le_floor (by simpa using hN)
  have hm : (m:ℝ) ≤ N := Nat.floor_le (by linarith)
  have hm' : N < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have mp : (1:ℝ) ≤ m := by exact_mod_cast mpos
  have hd : 0 < 1+|t| := by positivity
  have hrat := div_le_div_of_nonneg_right hm hd.le
  have hs := Real.sqrt_nonneg |t|
  have endp := endpoint N t hN
  constructor
  · intro ht
    have near := _root_.SpacedTail.logKernel_near m t (by linarith)
    have absorb : 1 ≤ 2*(N/(1+|t|)) := by
      rw [←mul_div_assoc, le_div_iff₀ hd]; linarith
    have hp : 0 ≤ N/(1+|t|) := by positivity
    have big := mul_le_mul_of_nonneg_right (show (50:ℝ) ≤ C from le_max_left ..) hp
    dsimp [m] at near hrat
    linarith
  · have hp : 0 ≤ N/(1+|t|) + Real.sqrt |t| := by positivity
    have absorb : 1 ≤ 2*(N/(1+|t|) + Real.sqrt |t|) := by
      by_cases ht : |t| ≤ 1
      · have h : 1 ≤ 2*(N/(1+|t|)) := by
          rw [←mul_div_assoc, le_div_iff₀ hd]; linarith
        linarith
      · have h : 1 ≤ Real.sqrt |t| := by
          simpa using Real.sqrt_le_sqrt (le_of_not_ge ht)
        linarith [show 0 ≤ N/(1+|t|) by positivity]
    have h := (full m t).trans (mul_le_mul_of_nonneg_left (add_le_add_left hrat _) (by linarith : 0 ≤ A))
    have big := mul_le_mul_of_nonneg_right (show A+2 ≤ C from le_max_right ..) hp
    dsimp [m] at h
    linarith

end
end AtlasLog.DyadicKernel
