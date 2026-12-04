import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic

/-! The analytic passage from energy-shifting blocks to a common dense
domain in a Hilbert direct sum. The block identities and energy bounds
are inputs so the transfer can be used with the FVLT oscillator modes. -/

noncomputable section
open scoped ENNReal BigOperators

namespace FVLT.VirasoroHilbert

variable {H : ℤ → Type*} [∀ j, NormedAddCommGroup (H j)]

def energyWeight (j : ℤ) : ℝ := 1 + (j.natAbs : ℝ)

theorem energyWeight_nonneg (j : ℤ) : 0 ≤ energyWeight j := by
  unfold energyWeight
  positivity

def Moment (k : ℕ) (v : ∀ j, H j) : Prop :=
  Summable fun j => energyWeight j ^ (2 * k) * ‖v j‖ ^ 2

/-- All polynomial energy moments of a vector are finite. -/
def Smooth (v : ∀ j, H j) : Prop := ∀ k : ℕ, Moment k v

def FiniteEnergySupport (v : ∀ j, H j) : Prop :=
  ∃ support : Finset ℤ, ∀ j ∉ support, v j = 0

theorem smooth_of_finite_energy_support {v : ∀ j, H j} (hv : FiniteEnergySupport v) :
    Smooth v := by
  obtain ⟨support, hs⟩ := hv
  intro k
  apply summable_of_ne_finset_zero (s := support)
  intro j hj
  simp [hs j hj]

theorem moment_zero_memℓp {v : ∀ j, H j} (hv : Moment 0 v) : Memℓp v 2 := by
  apply memℓp_gen
  simpa [Moment, Real.rpow_natCast] using hv

theorem dense_smooth : Dense { v : lp H 2 | Smooth (fun j => v j) } := by
  classical
  intro v
  have hsum := lp.hasSum_single (p := (2 : ℝ≥0∞)) (by norm_num) v
  refine mem_closure_of_tendsto hsum (Filter.Eventually.of_forall fun s => ?_)
  apply smooth_of_finite_energy_support
  refine ⟨s, fun j hj => ?_⟩
  change (∑ i ∈ s, lp.single (2 : ℝ≥0∞) i (v i)) j = 0
  rw [lp.coeFn_sum]
  simp only [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => lp.single_apply_ne _ _ _ (fun hij => hj (hij.symm ▸ hi))

variable [∀ j, NormedSpace ℂ (H j)]

/-- The input at energy `j + m` supplies the output at energy `j`. -/
abbrev Blocks (H : ℤ → Type*) [∀ j, NormedAddCommGroup (H j)]
    [∀ j, NormedSpace ℂ (H j)] :=
  (m j : ℤ) → H (j + m) →L[ℂ] H j

def act (B : Blocks H) (m : ℤ) (v : ∀ j, H j) (j : ℤ) : H j :=
  B m j (v (j + m))

private theorem energyWeight_shift (j m : ℤ) :
    energyWeight j ≤ energyWeight m * energyWeight (j + m) := by
  have hi : j.natAbs ≤ (j + m).natAbs + m.natAbs := by
    simpa using Int.natAbs_add_le (j + m) (-m)
  have h : (j.natAbs : ℝ) ≤ ((j + m).natAbs : ℝ) + (m.natAbs : ℝ) := by exact_mod_cast hi
  unfold energyWeight
  nlinarith [mul_nonneg (Nat.cast_nonneg (m.natAbs) : 0 ≤ (m.natAbs : ℝ))
    (Nat.cast_nonneg ((j + m).natAbs) : 0 ≤ ((j + m).natAbs : ℝ))]

/-- Each mode loses at most one polynomial energy moment. -/
theorem moment_act (B : Blocks H) (m : ℤ) (C : ℝ)
    (hB : ∀ j (x : H (j + m)), ‖B m j x‖ ≤ C * energyWeight (j + m) * ‖x‖)
    {v : ∀ j, H j} {k : ℕ} (hv : Moment (k + 1) v) : Moment k (act B m v) := by
  have hs := ((Equiv.addRight m).summable_iff.mpr hv).mul_left
    (energyWeight m ^ (2 * k) * C ^ 2)
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg (pow_nonneg (energyWeight_nonneg j) _) (sq_nonneg _))
    (fun j => ?_) hs
  change energyWeight j ^ (2 * k) * ‖B m j (v (j + m))‖ ^ 2 ≤
    (energyWeight m ^ (2 * k) * C ^ 2) *
      (energyWeight (j + m) ^ (2 * (k + 1)) * ‖v (j + m)‖ ^ 2)
  calc
    _ ≤ (energyWeight m * energyWeight (j + m)) ^ (2 * k) *
          (C * energyWeight (j + m) * ‖v (j + m)‖) ^ 2 := by
        apply mul_le_mul
        · exact pow_le_pow_left₀ (energyWeight_nonneg j) (energyWeight_shift j m) _
        · exact pow_le_pow_left₀ (norm_nonneg _) (hB j _) _
        · positivity
        · exact pow_nonneg (mul_nonneg (energyWeight_nonneg _) (energyWeight_nonneg _)) _
    _ = _ := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
        rw [mul_pow, mul_pow, mul_pow]
        ring

/-- A linear energy bound leaves the smooth domain invariant. -/
theorem smooth_act (B : Blocks H) (m : ℤ) (C : ℝ)
    (hB : ∀ j (x : H (j + m)), ‖B m j x‖ ≤ C * energyWeight (j + m) * ‖x‖)
    {v : ∀ j, H j} (hv : Smooth v) : Smooth (act B m v) :=
  fun k => moment_act B m C hB (hv (k + 1))

/-- Finite second energy moment suffices for every ordered product. -/
theorem twice_act_memℓp (B : Blocks H) (C : ℤ → ℝ)
    (hB : ∀ m j (x : H (j + m)), ‖B m j x‖ ≤ C m * energyWeight (j + m) * ‖x‖)
    (m n : ℤ) {v : ∀ j, H j} (hv : Moment 2 v) :
    Memℓp (act B m (act B n v)) 2 :=
  moment_zero_memℓp (moment_act B m (C m) (hB m)
    (moment_act B n (C n) (hB n) hv))

/-- The maximal block-sum graph in the Hilbert space is closed. -/
theorem isClosed_mode_graph (B : Blocks H) (m : ℤ) :
    IsClosed {p : lp H 2 × lp H 2 | ∀ j, p.2 j = act B m (fun i => p.1 i) j} := by
  have eval_continuous (i : ℤ) : Continuous fun f : lp H 2 => f i := by
    apply LipschitzWith.continuous (K := 1)
    intro f g
    simp only [ENNReal.coe_one, one_mul]
    rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg]
    simpa only [dist_eq_norm, lp.coeFn_sub, Pi.sub_apply] using
      lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (f - g) i
  have sets :
      {p : lp H 2 × lp H 2 | ∀ j, p.2 j = act B m (fun i => p.1 i) j} =
        ⋂ j, {p : lp H 2 × lp H 2 | p.2 j = act B m (fun i => p.1 i) j} := by
    ext p
    simp
  rw [sets]
  apply isClosed_iInter
  intro j
  exact isClosed_eq ((eval_continuous j).comp continuous_snd)
    ((B m j).continuous.comp ((eval_continuous (j + m)).comp continuous_fst))

def central (m n : ℤ) : ℂ :=
  if m + n = 0 then ((m : ℂ)^3 - (m : ℂ)) / 12 else 0

private theorem act_eq_of_coordinate (B : Blocks H) (m j : ℤ) {u v : ∀ i, H i}
    (h : u (j + m) = v (j + m)) : act B m u j = act B m v j :=
  congrArg (B m j) h

/-- For energy-shifting modes, the bracket at a fixed output energy only
uses the one input energy of that bracket. A single block therefore
transfers the finite-support identity to every sequence. -/
theorem bracket_from_finite_energy_support (B : Blocks H)
    (hfinite : ∀ m n (v : ∀ j, H j), FiniteEnergySupport v → ∀ j,
      act B m (act B n v) j - act B n (act B m v) j =
        ((m : ℂ) - n) • act B (m + n) v j + central m n • v j)
    (m n : ℤ) (v : ∀ j, H j) (j : ℤ) :
    act B m (act B n v) j - act B n (act B m v) j =
      ((m : ℂ) - n) • act B (m + n) v j + central m n • v j := by
  classical
  let u := Pi.single (j + (m + n)) (v (j + (m + n)))
  have hu : FiniteEnergySupport u := by
    refine ⟨{j + (m + n)}, fun i hi => ?_⟩
    have hne : i ≠ j + (m + n) := by simpa using hi
    simp [u, Pi.single_eq_of_ne hne]
  have hlocal : u (j + (m + n)) = v (j + (m + n)) := by simp [u]
  have hmn : act B m (act B n u) j = act B m (act B n v) j := by
    apply act_eq_of_coordinate
    apply act_eq_of_coordinate
    rw [add_assoc]
    exact hlocal
  have hnm : act B n (act B m u) j = act B n (act B m v) j := by
    apply act_eq_of_coordinate
    apply act_eq_of_coordinate
    rw [add_assoc, add_comm n m]
    exact hlocal
  have hc : central m n • u j = central m n • v j := by
    by_cases h : m + n = 0
    · have heq : u j = v j := by
        rw [show j = j + (m + n) by omega]
        exact hlocal
      rw [heq]
    · simp [central, h]
  have hb := hfinite m n u hu j
  rw [hmn, hnm, act_eq_of_coordinate B (m+n) j hlocal, hc] at hb
  exact hb

/-- The common dense space consists of actual vectors of the Hilbert direct sum. -/
def SmoothVector (H : ℤ → Type*) [∀ j, NormedAddCommGroup (H j)] :=
  {v : lp H 2 // Smooth (fun j => v j)}

/-- A mode acts within the common smooth domain. -/
def hilbertMode (B : Blocks H) (C : ℤ → ℝ)
    (hB : ∀ m j (x : H (j + m)), ‖B m j x‖ ≤ C m * energyWeight (j + m) * ‖x‖)
    (m : ℤ) (v : SmoothVector H) : SmoothVector H :=
  let hs := smooth_act B m (C m) (hB m) v.property
  ⟨⟨act B m (fun j => v.val j), moment_zero_memℓp (hs 0)⟩, hs⟩

/-- The charge-one identity is an equality in the completed Hilbert sum. -/
theorem hilbertMode_bracket (B : Blocks H) (C : ℤ → ℝ)
    (hB : ∀ m j (x : H (j + m)), ‖B m j x‖ ≤ C m * energyWeight (j + m) * ‖x‖)
    (hfinite : ∀ m n (v : ∀ j, H j), FiniteEnergySupport v → ∀ j,
      act B m (act B n v) j - act B n (act B m v) j =
        ((m : ℂ) - n) • act B (m + n) v j + central m n • v j)
    (m n : ℤ) (v : SmoothVector H) :
    let L := hilbertMode B C hB
    (L m (L n v)).val - (L n (L m v)).val =
      ((m : ℂ) - n) • (L (m + n) v).val + central m n • v.val := by
  apply lp.ext
  funext j
  exact bracket_from_finite_energy_support B hfinite m n (fun i => v.val i) j

end FVLT.VirasoroHilbert

#print axioms FVLT.VirasoroHilbert.dense_smooth
#print axioms FVLT.VirasoroHilbert.smooth_act
#print axioms FVLT.VirasoroHilbert.twice_act_memℓp
#print axioms FVLT.VirasoroHilbert.isClosed_mode_graph
#print axioms FVLT.VirasoroHilbert.hilbertMode_bracket
