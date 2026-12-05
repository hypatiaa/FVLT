import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.LocallyConstant.Basic

/-! The translated orbital integral and its right level symmetry in Liu §10.4. -/

open Set Function Topology MeasureTheory MeasureTheory.Measure

namespace LiuOrbitalStep

section StepIntegral

variable {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local constancy of a jointly locally constant integrand survives integration when the
integration variable has a common compact support. -/
theorem isLocallyConstant_integral_of_uniform_support (μ : Measure Y) (f : X × Y → E)
    (hf : IsLocallyConstant f) {C : Set Y} (hc : IsCompact C)
    (hzero : ∀ x y, y ∉ C → f (x,y) = 0) :
    IsLocallyConstant (fun x => ∫ y, f (x,y) ∂μ) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  let U : Set (X × Y) := {p | f p = f (x, p.2)}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hfixed : IsLocallyConstant (fun q : X × Y => f (x, q.2)) :=
      hf.comp_continuous (continuous_const.prodMk continuous_snd)
    filter_upwards [hf.eventually_eq p, hfixed.eventually_eq p] with q hq hq'
    exact hq.trans ((show f p = f (x, p.2) from hp).trans hq'.symm)
  obtain ⟨V, W, hVo, -, hxV, hCW, hVW⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := x)) hc hU (by
      rintro ⟨u, y⟩ ⟨hu, -⟩
      rcases (mem_singleton_iff.mp hu) with rfl
      rfl)
  refine ⟨V, hVo, hxV (mem_singleton x), ?_⟩
  intro u hu
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    change f (u, y) = f (x, y)
    by_cases hy : y ∈ C
    · exact hVW ⟨hu, hCW hy⟩
    · rw [hzero u y hy, hzero x y hy]

end StepIntegral

section OrbitalTensor

variable {G W E : Type*} [Group G] [MeasurableSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `pair a b` is the real-linear realization of `a ⊗ b*`. For Liu's tensor integral,
`test` is `W_Z`, `w` is `w_p`, and `density` is the head density `D^T_ϱ(p,1)`. -/
noncomputable def orbitalTensor (μ : Measure G) (test : G → W) (pair : W → W → E)
    (density : ℝ) (w l : G) : E :=
  density • ∫ y, pair (test y) (test (l * w⁻¹ * y)) ∂μ

/-- This is invariance under left multiplication of the argument `l` by the level group. -/
theorem orbitalTensor_left_level (μ : Measure G) (test : G → W) (pair : W → W → E)
    (density : ℝ) (w l k : G) (hk : ∀ y, test (k * y) = test y) :
    orbitalTensor μ test pair density w (k * l) = orbitalTensor μ test pair density w l := by
  unfold orbitalTensor
  simp only [mul_assoc, hk]

/-- The identity needed for the change `e ↦ k⁻¹ • e`. It uses left level invariance of `W_Z`
on the integration variable after conjugating the right multiplier through `w_p`. -/
theorem orbitalTensor_right_level (μ : Measure G) [MeasurableMul G] [IsMulLeftInvariant μ]
    (test : G → W) (pair : W → W → E) (density : ℝ) (w l k : G)
    (hk : ∀ y, test ((w * k * w⁻¹) * y) = test y) :
    orbitalTensor μ test pair density w (l * k) = orbitalTensor μ test pair density w l := by
  have hmul (y : G) : l * k * w⁻¹ * y = l * w⁻¹ * ((w * k * w⁻¹) * y) := by
    simp [mul_assoc]
  have hfun : (fun y => pair (test y) (test (l * k * w⁻¹ * y))) =
      fun y => pair (test ((w * k * w⁻¹) * y)) (test (l * w⁻¹ * ((w * k * w⁻¹) * y))) := by
    funext y
    rw [hmul y, hk y]
  unfold orbitalTensor
  rw [hfun, integral_mul_left_eq_self (fun y => pair (test y) (test (l * w⁻¹ * y)))
    (w * k * w⁻¹)]

/-- In the last-floor model the Weyl block commutes with the middle level action. -/
theorem orbitalTensor_right_level_of_commute (μ : Measure G) [MeasurableMul G]
    [IsMulLeftInvariant μ] (test : G → W) (pair : W → W → E) (density : ℝ) (w l k : G)
    (hcomm : Commute w k) (hk : ∀ y, test (k * y) = test y) :
    orbitalTensor μ test pair density w (l * k) = orbitalTensor μ test pair density w l := by
  apply orbitalTensor_right_level
  intro y
  simpa only [hcomm.eq, mul_assoc, mul_inv_cancel, mul_one] using hk y

variable [TopologicalSpace G] [IsTopologicalGroup G] [Zero W]

/-- Turn the joint support from the block elimination into local constancy and compact support
of the actual integral. The support premise concerns simultaneous nonzero values of the two
tests, before taking any integral. -/
theorem orbitalTensor_step [T2Space G] [BorelSpace G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] (test : G → W) (pair : W → W → E)
    (hpair_left : ∀ b, pair 0 b = 0) (hpair_right : ∀ a, pair a 0 = 0)
    (density : ℝ) (w : G) (htest : IsLocallyConstant test)
    {C : Set (G × G)} (hc : IsCompact C)
    (hC : ∀ l y, test y ≠ 0 → test (l * w⁻¹ * y) ≠ 0 → (l,y) ∈ C) :
    IsLocallyConstant (orbitalTensor μ test pair density w) ∧
      HasCompactSupport (orbitalTensor μ test pair density w) ∧
      ∀ l, Integrable (fun y => pair (test y) (test (l * w⁻¹ * y))) μ := by
  have hzero (l y : G) (h : (l,y) ∉ C) : pair (test y) (test (l * w⁻¹ * y)) = 0 := by
    by_cases hy : test y = 0
    · rw [hy, hpair_left]
    · have hly : test (l * w⁻¹ * y) = 0 := by
        by_contra hne
        exact h (hC l y hy hne)
      rw [hly, hpair_right]
  have hleft : IsLocallyConstant (fun p : G × G => test p.2) := htest.comp_continuous continuous_snd
  have hright : IsLocallyConstant (fun p : G × G => test (p.1 * w⁻¹ * p.2)) :=
    htest.comp_continuous ((continuous_fst.mul continuous_const).mul continuous_snd)
  have hjoint : IsLocallyConstant (fun p : G × G => pair (test p.2) (test (p.1 * w⁻¹ * p.2))) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    filter_upwards [hleft.eventually_eq p, hright.eventually_eq p] with q hl hr
    rw [hl, hr]
  have hloc := isLocallyConstant_integral_of_uniform_support μ _ hjoint
    (hc.image continuous_snd) (fun l y hy => hzero l y (fun h => hy ⟨(l,y), h, rfl⟩))
  refine ⟨?_, ?_, ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq] at hloc ⊢
    intro l
    filter_upwards [hloc l] with l' hl'
    exact congrArg (fun t => density • t) hl'
  · refine (hc.image continuous_fst).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ (hc.image continuous_fst).isClosed)
    intro l hl
    by_contra hn
    have hi : (∫ y, pair (test y) (test (l * w⁻¹ * y)) ∂μ) = 0 := by
      have eq : (fun y => pair (test y) (test (l * w⁻¹ * y))) = fun _ => 0 :=
        funext fun y => hzero l y (fun h => hn ⟨(l,y), h, rfl⟩)
      rw [eq, integral_zero]
    exact hl (by simp [orbitalTensor, hi])
  · intro l
    have hlocal : IsLocallyConstant (fun y => pair (test y) (test (l * w⁻¹ * y))) :=
      hjoint.comp_continuous (continuous_const.prodMk continuous_id)
    have hcompact := hc.image continuous_snd
    apply hlocal.continuous.integrable_of_hasCompactSupport
    refine hcompact.of_isClosed_subset isClosed_closure
      (closure_minimal ?_ hcompact.isClosed)
    intro y hy
    by_contra hn
    exact hy (hzero l y (fun h => hn ⟨(l,y), h, rfl⟩))

end OrbitalTensor

section OrbitIntegral

variable {G A E : Type*} [Group G] [MulAction G A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Average on `H`, the stabilizer of the marked vector, before choosing the lift on the quadric. -/
noncomputable def orbitIntegral (H : Subgroup G) [MeasurableSpace H]
    (ν : Measure H) (B : G → E) (l : G) : E := ∫ h : H, B ((h : G) * l) ∂ν

theorem orbitIntegral_lift_independent (H : Subgroup G) [MeasurableSpace H]
    [MeasurableMul H] (ν : Measure H) [IsMulRightInvariant ν] (B : G → E)
    (z : A) (hH : ∀ g : G, g ∈ H ↔ g • z = z) (l l' : G)
    (h : l'⁻¹ • z = l⁻¹ • z) :
    orbitIntegral H ν B l' = orbitIntegral H ν B l := by
  have hfix : (l' * l⁻¹) • z = z := by rw [mul_smul, ← h, smul_inv_smul]
  let a : H := ⟨l' * l⁻¹, (hH _).mpr hfix⟩
  have heq : (a : G) * l = l' := by simp [a, mul_assoc]
  unfold orbitIntegral
  calc
    (∫ h : H, B ((h : G) * l') ∂ν) =
        ∫ h : H, B (((h * a : H) : G) * l) ∂ν := by simp [mul_assoc, heq]
    _ = ∫ h : H, B ((h : G) * l) ∂ν :=
      integral_mul_right_eq_self (fun h : H => B ((h : G) * l)) a

theorem orbitIntegral_right_level (H : Subgroup G) [MeasurableSpace H]
    (ν : Measure H) (B : G → E) (l k : G) (hk : ∀ g, B (g * k) = B g) :
    orbitIntegral H ν B (l * k) = orbitIntegral H ν B l := by
  unfold orbitIntegral
  simp only [← mul_assoc, hk]

end OrbitIntegral

#print axioms isLocallyConstant_integral_of_uniform_support
#print axioms orbitalTensor_left_level
#print axioms orbitalTensor_right_level
#print axioms orbitalTensor_right_level_of_commute
#print axioms orbitalTensor_step
#print axioms orbitIntegral_lift_independent
#print axioms orbitIntegral_right_level

end LiuOrbitalStep
