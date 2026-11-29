import Salt.ExpSum.ZetaGrowth

open Finset Salt.ExpSum
open scoped BigOperators

namespace SpacedTail

noncomputable def logKernel (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Ioc N (2*N), Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)

private theorem logKernel_repr (N : ℕ) (t : ℝ) :
    ‖logKernel N t‖ = ‖∑ n ∈ Ioc (N : ℤ) (2*N), eR (phi |t| n)‖ := by
  have h : logKernel N t = ∑ n ∈ Ioc (N : ℤ) (2*N), eR (phi (-t) n) := by
    unfold logKernel
    apply Finset.sum_nbij' (i := fun n : ℕ => (n : ℤ)) (j := Int.toNat)
    · intro n hn; rw [mem_Ioc] at hn ⊢; omega
    · intro n hn; rw [mem_Ioc] at hn ⊢; omega
    · intro n _; simp
    · intro n hn; rw [mem_Ioc] at hn; omega
    · intro n _; unfold eR phi; congr 1; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [h]
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    convert norm_sum_eR_neg (Ioc (N : ℤ) (2*N)) (phi t) using 2
    apply sum_congr rfl
    intro n _; congr 1; unfold phi; ring
  · rw [abs_of_nonpos (le_of_not_ge ht)]

theorem logKernel_trivial (N : ℕ) (t : ℝ) : ‖logKernel N t‖ ≤ N := by
  unfold logKernel
  apply (norm_sum_le _ _).trans
  simp only [Complex.norm_exp_ofReal_mul_I, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
  simp [two_mul]

/-- The first derivative bound in the complete range |t| ≤ N. -/
theorem logKernel_near (N : ℕ) (t : ℝ) (htN : |t| ≤ N) :
    ‖logKernel N t‖ ≤ 48 * ((N : ℝ) / (1 + |t|)) := by
  have hd : 0 < 1 + |t| := by positivity
  by_cases hs : |t| ≤ 1
  · refine (logKernel_trivial N t).trans ?_
    rw [← mul_div_assoc, le_div_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) N)]
  · have ht : 1 < |t| := lt_of_not_ge hs
    have hN1 : 1 ≤ N := by
      by_contra! hn
      have hzero : N = 0 := by omega
      rw [hzero, Nat.cast_zero] at htN
      linarith
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    rw [logKernel_repr]
    refine (zeta_block_kusmin |t| (by linarith) N htN hN1).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) hd]
    have hA : 2 * Real.pi * (2 * (N : ℝ) + 1) ≤ 24 * N := by
      nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le
        (show 0 ≤ 2 * (N : ℝ) + 1 by positivity)]
    calc _ ≤ (24 * N) * (1 + |t|) := mul_le_mul_of_nonneg_right hA hd.le
         _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg (α := ℝ) N)]

private theorem high_bound (C : ℝ) (hC : 1 ≤ C)
    (hb : ∀ (t : ℝ) (N : ℕ) (lam : ℝ), 0 < t → 2 ≤ N →
      lam = t / (2 * Real.pi) * (((2*N+2 : ℕ) : ℝ)^2)⁻¹ →
      ‖∑ n ∈ Ioc (N : ℤ) (2*N), eR (phi t n)‖ ≤
        C * ((N : ℝ) * Real.sqrt lam + (Real.sqrt lam)⁻¹))
    (N : ℕ) (t : ℝ) (htN : (N : ℝ) ≤ t) (hN : 2 ≤ N) :
    ‖∑ n ∈ Ioc (N : ℤ) (2*N), eR (phi t n)‖ ≤ 13*C*Real.sqrt t := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ht : 0 < t := by linarith
  let q : ℝ := (2*N+2 : ℕ)
  have hq : q = 2 * (N : ℝ) + 2 := by simp [q]
  have hqpos : 0 < q := by rw [hq]; positivity
  let p := Real.sqrt (2*Real.pi)
  have hp2 : p^2 = 2*Real.pi := Real.sq_sqrt (by positivity)
  have hp0 : 0 < p := Real.sqrt_pos.mpr (by positivity)
  have hp : 1 ≤ p := by nlinarith [Real.pi_gt_three]
  have hp3 : p ≤ 3 := by nlinarith [Real.pi_lt_four]
  have hts : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hts2 := Real.sq_sqrt ht.le
  let lam := t / (2 * Real.pi) * (q^2)⁻¹
  have hlam : Real.sqrt lam = Real.sqrt t / (p*q) := by
    rw [show lam = t / ((2*Real.pi)*q^2) by dsimp [lam]; ring]
    rw [Real.sqrt_div ht.le, Real.sqrt_mul (by positivity), Real.sqrt_sq hqpos.le]
  have h1 : (N:ℝ) * Real.sqrt lam ≤ Real.sqrt t := by
    rw [hlam, ← mul_div_assoc, div_le_iff₀ (mul_pos hp0 hqpos)]
    have hdom : (N:ℝ) ≤ p*q := by nlinarith [mul_le_mul_of_nonneg_right hp hqpos.le]
    simpa [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_left hdom hts.le
  have h2 : (Real.sqrt lam)⁻¹ ≤ 12*Real.sqrt t := by
    rw [hlam, inv_div, div_le_iff₀ hts]
    nlinarith [mul_le_mul_of_nonneg_right hp3 hqpos.le]
  refine (hb t N lam ht hN rfl).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0 ≤ C by linarith)]

/-- Uniform logarithmic Gram kernel. The square-root term vanishes at zero frequency. -/
theorem logKernel_bound : ∃ A : ℝ, 1 ≤ A ∧ ∀ (N : ℕ) (t : ℝ),
    ‖logKernel N t‖ ≤ A * ((N : ℝ) / (1 + |t|) + Real.sqrt |t|) := by
  obtain ⟨C, hC, hb⟩ := zeta_block_vdC 2 (by norm_num)
  refine ⟨48 + 13*C, by linarith, ?_⟩
  intro N t
  have hterm : 0 ≤ (N : ℝ) / (1+|t|) := by positivity
  have hs := Real.sqrt_nonneg |t|
  by_cases h : |t| ≤ N
  · refine (logKernel_near N t h).trans ?_
    nlinarith [mul_nonneg (show 0 ≤ C by linarith) hterm,
      mul_nonneg (show 0 ≤ C by linarith) hs]
  · have hNt : (N : ℝ) ≤ |t| := le_of_lt (lt_of_not_ge h)
    by_cases hN : 2 ≤ N
    · rw [logKernel_repr]
      have hb' := high_bound C hC (by
        intro u k l hu hk hl
        have h := hb u k l hu hk (by simpa using hl)
        norm_num [Real.sqrt_eq_rpow, Real.rpow_neg (show 0 ≤ l by rw [hl]; positivity),
          one_div] at h ⊢
        exact h) N |t| hNt hN
      nlinarith [mul_nonneg (show 0 ≤ C by linarith) hterm]
    · have hN' : N = 0 ∨ N = 1 := by omega
      rcases hN' with rfl | rfl
      · simp [logKernel]; positivity
      · have h1 : 1 ≤ Real.sqrt |t| := by
          exact Real.one_le_sqrt.mpr (by simpa using hNt)
        refine (logKernel_trivial 1 t).trans ?_
        nlinarith [mul_nonneg (show 0 ≤ C by linarith) hterm,
          mul_nonneg (show 0 ≤ C by linarith) hs]

#print axioms logKernel_near
#print axioms logKernel_bound

end SpacedTail
