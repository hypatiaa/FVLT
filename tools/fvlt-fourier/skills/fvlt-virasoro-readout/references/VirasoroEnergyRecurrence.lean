import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! Convert the vacuum commutator at a fixed positive mode to a linear
energy bound. The source-level oscillator adjointness and commutator
enter through the norm identities of the finite-energy blocks. -/

noncomputable section
namespace FVLT.VirasoroHilbert

theorem square_opNorm_bound
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (U : E →L[ℂ] F) (D : E →L[ℂ] G) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ‖U x‖ ^ 2 ≤ ‖D x‖ ^ 2 + c * ‖x‖ ^ 2) :
    ‖U‖ ^ 2 ≤ ‖D‖ ^ 2 + c := by
  have hnonneg : 0 ≤ ‖D‖ ^ 2 + c := add_nonneg (sq_nonneg _) hc
  have hnorm : ‖U‖ ≤ Real.sqrt (‖D‖ ^ 2 + c) := by
    apply U.opNorm_le_bound (Real.sqrt_nonneg _)
    intro x
    have hD : ‖D x‖ ^ 2 ≤ (‖D‖ * ‖x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (D.le_opNorm x) 2
    have hsq : ‖U x‖ ^ 2 ≤ (Real.sqrt (‖D‖ ^ 2 + c) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnonneg]
      exact (h x).trans (by nlinarith only [hD])
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1 hsq
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (Real.sq_sqrt hnonneg)

/-- The one-step energy recurrence for the squared raising norm has a
quadratic majorant independent of the dimensions of the energy blocks. -/
theorem raising_norm_recurrence (m : ℕ) (hm : 0 < m) (κ : ℝ) (hκ : 0 ≤ κ)
    (a : ℕ → ℝ)
    (hbase : ∀ e < m, a e ≤ 2 * (m : ℝ) * (e : ℝ) + κ)
    (hstep : ∀ e, a (e + m) ≤ a e + 2 * (m : ℝ) * ((e + m : ℕ) : ℝ) + κ) :
    ∀ e, a e ≤ (2 * (m : ℝ) + κ) * ((e : ℝ) + 1) ^ 2 := by
  let C : ℝ := 2 * (m : ℝ) + κ
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlinear (e : ℕ) : 2 * (m : ℝ) * (e : ℝ) + κ ≤ C * ((e : ℝ) + 1) := by
    dsimp [C]
    nlinarith only [hκ, hm', mul_nonneg hκ (Nat.cast_nonneg e)]
  intro e
  change a e ≤ C * ((e : ℝ) + 1) ^ 2
  induction e using Nat.strong_induction_on with
  | h e ih =>
      by_cases hsmall : e < m
      · have he : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg _
        have hsq : (e : ℝ) + 1 ≤ ((e : ℝ) + 1) ^ 2 := by nlinarith only [he, sq_nonneg (e : ℝ)]
        exact (hbase e hsmall).trans ((hlinear e).trans (mul_le_mul_of_nonneg_left hsq hC))
      · let t := e - m
        have he : t + m = e := by dsimp [t]; omega
        have ht : t < e := by dsimp [t]; omega
        have htr : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
        have hdiff : ((t : ℝ) + 1) ^ 2 + ((t : ℝ) + (m : ℝ) + 1) ≤
            ((t : ℝ) + (m : ℝ) + 1) ^ 2 := by
          have hp := mul_nonneg (sub_nonneg.mpr hm') (by positivity :
            0 ≤ 2 * (t : ℝ) + (m : ℝ) + 2)
          nlinarith only [htr, hm', hp]
        rw [← he]
        calc
          a (t + m) ≤ a t + (2 * (m : ℝ) * ((t + m : ℕ) : ℝ) + κ) := by
            linarith only [hstep t]
          _ ≤ C * ((t : ℝ) + 1) ^ 2 + C * (((t + m : ℕ) : ℝ) + 1) :=
            add_le_add (ih t ht) (hlinear (t + m))
          _ ≤ C * (((t + m : ℕ) : ℝ) + 1) ^ 2 := by
            rw [← mul_add, Nat.cast_add]
            exact mul_le_mul_of_nonneg_left hdiff hC

/-- Closed-form energy majorant for both directions, from block
adjointness and the squared-norm form of the positive-mode bracket. -/
theorem linear_bound_from_paired_blocks
    {H : ℕ → Type*} [∀ e, NormedAddCommGroup (H e)] [∀ e, NormedSpace ℂ (H e)]
    (m : ℕ) (hm : 0 < m) (κ : ℝ) (hκ : 0 ≤ κ)
    (U : ∀ e, H e →L[ℂ] H (e + m)) (D : ∀ e, H e →L[ℂ] H (e - m))
    (hzero : ∀ e < m, D e = 0)
    (hpair : ∀ e, ‖D (e + m)‖ = ‖U e‖)
    (hbracket : ∀ e x, ‖U e x‖ ^ 2 = ‖D e x‖ ^ 2 + (2 * (m : ℝ) * (e : ℝ) + κ) * ‖x‖ ^ 2) :
    ∀ e, ‖U e‖ ≤ Real.sqrt (2 * (m : ℝ) + κ) * ((e : ℝ) + 1) ∧
      ‖D e‖ ≤ Real.sqrt (2 * (m : ℝ) + κ) * ((e : ℝ) + 1) := by
  have hc : ∀ e : ℕ, 0 ≤ 2 * (m : ℝ) * (e : ℝ) + κ := fun e => by positivity
  have hu (e : ℕ) : ‖U e‖ ^ 2 ≤ ‖D e‖ ^ 2 + (2 * (m : ℝ) * (e : ℝ) + κ) :=
    square_opNorm_bound (U e) (D e) (hc e) fun x => (hbracket e x).le
  have hA := raising_norm_recurrence m hm κ hκ (fun e => ‖U e‖ ^ 2)
  have hbase : ∀ e < m, ‖U e‖ ^ 2 ≤ 2 * (m : ℝ) * (e : ℝ) + κ := by
    intro e he
    simpa [hzero e he] using hu e
  have hstep : ∀ e, ‖U (e + m)‖ ^ 2 ≤ ‖U e‖ ^ 2 + 2 * (m : ℝ) * ((e + m : ℕ) : ℝ) + κ := by
    intro e
    simpa [hpair e, add_assoc] using hu (e + m)
  have hC : 0 ≤ 2 * (m : ℝ) + κ := by positivity
  have hr (e : ℕ) : ‖U e‖ ≤ Real.sqrt (2 * (m : ℝ) + κ) * ((e : ℝ) + 1) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [mul_pow, Real.sq_sqrt hC]
    exact hA hbase hstep e
  intro e
  refine ⟨hr e, ?_⟩
  by_cases he : e < m
  · rw [hzero e he, norm_zero]
    positivity
  · have hh : e - m + m = e := by omega
    have hd := congrArg (fun j => ‖D j‖) hh
    rw [← hd, hpair]
    apply (hr (e - m)).trans
    gcongr
    exact Nat.sub_le _ _

end FVLT.VirasoroHilbert

#print axioms FVLT.VirasoroHilbert.square_opNorm_bound
#print axioms FVLT.VirasoroHilbert.raising_norm_recurrence
#print axioms FVLT.VirasoroHilbert.linear_bound_from_paired_blocks
