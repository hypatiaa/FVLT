import OrbitalBesselCompact
import OrbitalTensor

/-! Use the compact set recovered from the Witt blocks to integrate the Bessel tensor. -/

open Set Function Topology MeasureTheory MeasureTheory.Measure LiuOrbitalStep
open scoped Matrix

namespace LiuOrbitalSupport

section LevelTest

variable {G I A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Normalization of `J` by each chosen level representative transfers right `J`-invariance
from the scalar Bessel test to its finite coordinate vector. -/
theorem coordinateTest_right_level (J : Subgroup G) (χ : G → A)
    (hχ : ∀ g j, j ∈ J → χ (g*j) = χ g)
    (rep : I → G) (hnorm : ∀ c j, j ∈ J → rep c * j * (rep c)⁻¹ ∈ J)
    (x j : G) (hj : j ∈ J) : coordinateTest χ rep (x*j) = coordinateTest χ rep x := by
  funext c
  unfold coordinateTest
  have equiv : x * j * (rep c)⁻¹ = (x * (rep c)⁻¹) * (rep c * j * (rep c)⁻¹) := by group
  rw [equiv, hχ _ _ (hnorm c j hj)]

theorem coordinateTest_isLocallyConstant (J : Subgroup G) (hJ : IsOpen (J : Set G))
    (χ : G → A) (hχ : ∀ g j, j ∈ J → χ (g*j) = χ g)
    (rep : I → G) (hnorm : ∀ c j, j ∈ J → rep c * j * (rep c)⁻¹ ∈ J) :
    IsLocallyConstant (coordinateTest χ rep) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(fun y => x⁻¹ * y) ⁻¹' (J : Set G), hJ.preimage (continuous_const.mul continuous_id),
    ?_, ?_⟩
  · change x⁻¹ * x ∈ J
    rw [inv_mul_cancel]
    exact J.one_mem
  · intro y hy
    have eq := coordinateTest_right_level J χ hχ rep hnorm x (x⁻¹ * y) hy
    simpa only [mul_inv_cancel_left] using eq

end LevelTest

section Integral

variable {X G W E : Type*} [TopologicalSpace X] [T2Space X]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Zero W] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Relative form of the orbital tensor step theorem, with a parameter group or subspace
mapping continuously into the group of the integration variable. -/
theorem orbitalTensor_relative_step (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (ι : X → G) (hι : Continuous ι) (test : G → W) (htest : IsLocallyConstant test)
    (pair : W → W → E) (hleft : ∀ b, pair 0 b = 0) (hright : ∀ a, pair a 0 = 0)
    (density : ℝ) (w : G) {C : Set (X × G)} (hc : IsCompact C)
    (hC : ∀ x y, test y ≠ 0 → test (ι x * w⁻¹ * y) ≠ 0 → (x,y) ∈ C) :
    IsLocallyConstant (fun x => orbitalTensor μ test pair density w (ι x)) ∧
      HasCompactSupport (fun x => orbitalTensor μ test pair density w (ι x)) ∧
      ∀ x, Integrable (fun y => pair (test y) (test (ι x * w⁻¹ * y))) μ := by
  let f (q : X × G) := pair (test q.2) (test (ι q.1 * w⁻¹ * q.2))
  have hz (q : X × G) (hq : q ∉ C) : f q = 0 := by
    rcases q with ⟨x, y⟩
    by_cases hy : test y = 0
    · simp only [f, hy, hleft]
    · have hly : test (ι x * w⁻¹ * y) = 0 := by
        by_contra hn
        exact hq (hC x y hy hn)
      simp only [f, hly, hright]
  have hjoint : IsLocallyConstant f := by
    have h₁ := htest.comp_continuous (continuous_snd : Continuous (Prod.snd : X × G → G))
    have h₂ := htest.comp_continuous (((hι.comp continuous_fst).mul continuous_const).mul continuous_snd :
      Continuous (fun q : X × G => ι q.1 * w⁻¹ * q.2))
    rw [IsLocallyConstant.iff_eventually_eq]
    intro q
    filter_upwards [h₁.eventually_eq q, h₂.eventually_eq q] with p hp₁ hp₂
    exact congrArg₂ pair hp₁ hp₂
  have hyzero (x : X) (y : G) (hn : y ∉ Prod.snd '' C) : f (x,y) = 0 :=
    hz (x,y) (fun h => hn ⟨(x,y), h, rfl⟩)
  have hloc := isLocallyConstant_integral_of_uniform_support μ f hjoint (hc.image continuous_snd) hyzero
  refine ⟨?_, ?_, ?_⟩
  · exact hloc.comp (density • ·)
  · have hcompact := hc.image continuous_fst
    refine hcompact.of_isClosed_subset isClosed_closure (closure_minimal ?_ hcompact.isClosed)
    intro x hx
    by_contra hn
    have eq : (fun y => f (x,y)) = fun _ => 0 := funext fun y =>
      hz (x,y) (fun h => hn ⟨(x,y), h, rfl⟩)
    apply hx
    change density • (∫ y, f (x,y) ∂μ) = 0
    rw [eq, integral_zero, smul_zero]
  · intro x
    have hxc := hjoint.comp_continuous (continuous_const.prodMk continuous_id :
      Continuous (fun y : G => (x,y)))
    apply hxc.continuous.integrable_of_hasCompactSupport
    have hcompact := hc.image continuous_snd
    refine hcompact.of_isClosed_subset isClosed_closure (closure_minimal ?_ hcompact.isClosed)
    intro y hy
    by_contra hn
    exact hy (hyzero x y hn)

end Integral

section LastFloor

variable {G W E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Zero W] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pull the recovered ambient compact set back to `G_ϱ × G_T`, where the tensor is defined. -/
theorem orbitalTensor_on_closed_last_floor (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (L : Subgroup G) (hL : IsClosed (L : Set G)) (test : G → W) (htest : IsLocallyConstant test)
    (pair : W → W → E) (hleft : ∀ b, pair 0 b = 0) (hright : ∀ a, pair a 0 = 0)
    (density : ℝ) (w : G) {C : Set (G × G)} (hc : IsCompact C)
    (hC : ∀ l ∈ L, ∀ y, test y ≠ 0 → test (l * w⁻¹ * y) ≠ 0 → (l,y) ∈ C) :
    IsLocallyConstant (fun l : L => orbitalTensor μ test pair density w l) ∧
      HasCompactSupport (fun l : L => orbitalTensor μ test pair density w l) ∧
      ∀ l : L, Integrable (fun y => pair (test y) (test ((l : G) * w⁻¹ * y))) μ := by
  let embed : L × G → G × G := fun p => ((p.1 : G), p.2)
  have he : IsClosedEmbedding embed := hL.isClosedEmbedding_subtypeVal.prodMap IsClosedEmbedding.id
  exact orbitalTensor_relative_step μ ((↑) : L → G) continuous_subtype_val test htest pair hleft
    hright density w (he.isCompact_preimage hc) (fun l y hy hly => hC l l.property y hy hly)

end LastFloor

set_option maxHeartbeats 1000000 in
/-- The integrated fixed-head result. The compact support of the two-factor test, its Haar
integrability, and the step property of `V_p` are conclusions. -/
theorem besselTensor_step_from_witt_model
    {R G I A E : Type*} {n m : ℕ} [CommRing R] [StarRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [ContinuousStar R] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [Zero A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (U Jlevel K Lgroup : Subgroup G) (hJK : Jlevel ≤ K) (hK : IsCompact (K : Set G))
    (hJopen : IsOpen (Jlevel : Set G)) (hLclosed : IsClosed (Lgroup : Set G))
    (χ : G → A) (hχ : ∀ g, χ g ≠ 0 → ∃ u ∈ U, ∃ j ∈ Jlevel, g = u * j)
    (hχright : ∀ g j, j ∈ Jlevel → χ (g*j) = χ g)
    (rep : I → G) (hrep : ∀ c, rep c ∈ K)
    (hnorm : ∀ c j, j ∈ Jlevel → rep c * j * (rep c)⁻¹ ∈ Jlevel)
    (ρ : G →* WittMatrix R n m) (hρ : IsClosedEmbedding ρ)
    (J Jinv : Matrix (Fin m) (Fin m) R) (hJ : Jinv * J = 1)
    (hgram : ∀ g, (ρ g)ᴴ * wittGram J * ρ g = wittGram J)
    (p : Fin n → Rˣ) (Q : Square R n) (w : G)
    (hw : ρ w = headMiddle (headDiagonal p) Q 1)
    (hU : ∀ u ∈ U, ∃ b : WittUpper R n m,
      ρ u = b.matrix ∧ LowerUnitriangular b.E ∧ UpperUnitriangular b.A)
    (hL : ∀ l ∈ Lgroup, ∃ d : Matrix (Fin m) (Fin m) R, ρ l = middleOnly d)
    (pair : (I → A) → (I → A) → E) (hleft : ∀ b, pair 0 b = 0)
    (hright : ∀ a, pair a 0 = 0) (density : ℝ) :
    IsLocallyConstant (fun l : Lgroup => orbitalTensor μ (coordinateTest χ rep) pair density w l) ∧
      HasCompactSupport (fun l : Lgroup => orbitalTensor μ (coordinateTest χ rep) pair density w l) ∧
      ∀ l : Lgroup, Integrable
        (fun y => pair (coordinateTest χ rep y) (coordinateTest χ rep ((l : G) * w⁻¹ * y))) μ := by
  obtain ⟨C, hc, hC⟩ := exists_compact_bessel_support U Jlevel K Lgroup hJK hK χ hχ rep hrep
    ρ hρ J Jinv hJ hgram p Q w hw hU hL
  have htest := coordinateTest_isLocallyConstant Jlevel hJopen χ hχright rep hnorm
  exact orbitalTensor_on_closed_last_floor μ Lgroup hLclosed _ htest pair hleft hright density w hc hC

#print axioms coordinateTest_isLocallyConstant
#print axioms orbitalTensor_relative_step
#print axioms orbitalTensor_on_closed_last_floor
#print axioms besselTensor_step_from_witt_model

end LiuOrbitalSupport
