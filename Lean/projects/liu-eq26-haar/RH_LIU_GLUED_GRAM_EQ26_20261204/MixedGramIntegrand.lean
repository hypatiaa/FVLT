import OrbitalTensor
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Liu §13.2.2, pp. 131–132: the sum of the amplified common-entry pairings.

`arch p` denotes the scaled archimedean tensor `a∞ₚ I∞(wₚσ)` for the fixed final
entry. `V p l` denotes the coordinates of the finite orbital tensor from §10.4.
The products below are conjugate linear in the first argument and linear in the second.
-/

open Set Function Topology MeasureTheory MeasureTheory.Measure
open scoped BigOperators ComplexConjugate

namespace LiuOrbitalStep

section MixedGram

variable {P R X A : Type*} [Fintype P] [Fintype R]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A]

/-- The matrix `G_t` is the Gram matrix of the scaled archimedean tensors. -/
noncomputable def archGram (arch : P → A) (p q : P) : ℂ := inner ℂ (arch p) (arch q)

/-- The finite pairing uses the counting coordinates on the residue pairs. -/
noncomputable def residueInner (a b : R → ℂ) : ℂ := ∑ r, conj (a r) * b r

/-- The real-valued representative of Liu's mixed Gram sum. The expansion theorem below
shows that the complex sum is exactly real before taking its real part. -/
noncomputable def mixedGramIntegrand (arch : P → A) (V : P → X → R → ℂ) (l : X) : ℝ :=
  (∑ p, ∑ q, archGram arch p q * residueInner (V p l) (V q l)).re

theorem mixedGram_complex_eq (arch : P → A) (V : P → X → R → ℂ) (l : X) :
    (∑ p, ∑ q, archGram arch p q * residueInner (V p l) (V q l)) =
      ((∑ r, ‖∑ p, V p l r • arch p‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  simp only [archGram, residueInner, Finset.mul_sum]
  let term (p q : P) (r : R) := inner ℂ (arch p) (arch q) * (conj (V p l r) * V q l r)
  change (∑ p, ∑ q, ∑ r, term p q r) = ∑ r, ((‖∑ p, V p l r • arch p‖ ^ 2 : ℝ) : ℂ)
  calc
    (∑ p, ∑ q, ∑ r, term p q r) = ∑ p, ∑ r, ∑ q, term p q r :=
      Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ r, ∑ p, ∑ q, term p q r := Finset.sum_comm
    _ = ∑ r, ((‖∑ p, V p l r • arch p‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      let v : A := ∑ p, V p l r • arch p
      calc
        (∑ p, ∑ q, term p q r) = inner ℂ v v := by
          dsimp only [v]
          rw [sum_inner]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [term, inner_smul_left, inner_smul_right]
          ring
        _ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
          have h := (inner_self_ofReal_re (𝕜 := ℂ) v).symm
          rw [← norm_sq_eq_re_inner (𝕜 := ℂ)] at h
          exact h

/-- Liu's squared-norm expression, with one term for each pair of level residues. -/
theorem mixedGramIntegrand_eq_sum_norm_sq (arch : P → A) (V : P → X → R → ℂ) (l : X) :
    mixedGramIntegrand arch V l = ∑ r, ‖∑ p, V p l r • arch p‖ ^ 2 := by
  rw [mixedGramIntegrand, mixedGram_complex_eq, Complex.ofReal_re]

theorem mixedGramIntegrand_nonneg (arch : P → A) (V : P → X → R → ℂ) (l : X) :
    0 ≤ mixedGramIntegrand arch V l := by
  rw [mixedGramIntegrand_eq_sum_norm_sq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mixedGramIntegrand_congr (arch : P → A) (V : P → X → R → ℂ) {x y : X}
    (h : ∀ p, V p x = V p y) : mixedGramIntegrand arch V x = mixedGramIntegrand arch V y := by
  simp only [mixedGramIntegrand, h]

theorem mixedGramIntegrand_step [TopologicalSpace X] (arch : P → A) (V : P → X → R → ℂ)
    (hloc : ∀ p, IsLocallyConstant (V p)) (hcompact : ∀ p, HasCompactSupport (V p)) :
    IsLocallyConstant (mixedGramIntegrand arch V) ∧ HasCompactSupport (mixedGramIntegrand arch V) := by
  refine ⟨?_, ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have h : ∀ᶠ y in 𝓝 x, ∀ p, V p y = V p x := by
      rw [Filter.eventually_all]
      exact fun p => (hloc p).eventually_eq x
    filter_upwards [h] with y hy
    exact mixedGramIntegrand_congr arch V hy
  · have hC : IsCompact (⋃ p, tsupport (V p)) := isCompact_iUnion hcompact
    refine hC.of_isClosed_subset isClosed_closure (closure_minimal ?_ ?_)
    · intro x hx
      by_contra hn
      have hz (p : P) : V p x = 0 := by
        by_contra hp
        exact hn (Set.mem_iUnion.mpr ⟨p, subset_closure hp⟩)
      exact hx (by simp [mixedGramIntegrand, residueInner, hz])
    · exact isClosed_iUnion_of_finite fun _ => isClosed_closure

theorem mixedGramIntegrand_left_level [Mul X] (arch : P → A) (V : P → X → R → ℂ)
    (l k : X) (hk : ∀ p y, V p (k * y) = V p y) :
    mixedGramIntegrand arch V (k * l) = mixedGramIntegrand arch V l :=
  mixedGramIntegrand_congr arch V fun p => hk p l

theorem mixedGramIntegrand_right_level [Mul X] (arch : P → A) (V : P → X → R → ℂ)
    (l k : X) (hk : ∀ p y, V p (y * k) = V p y) :
    mixedGramIntegrand arch V (l * k) = mixedGramIntegrand arch V l :=
  mixedGramIntegrand_congr arch V fun p => hk p l

end MixedGram

section RealPlaces

variable {P Places : Type*} [Fintype Places] [DecidableEq Places]
  {D : Places → Type*} [∀ v, Fintype (D v)]

/-- The tensor of the real-place vectors in orthonormal coordinates. The local coordinates
include the scales `Aₚ` of §11.3 at the marked common last entry. -/
noncomputable def archProductVector (localTensor : ∀ v, P → D v → ℂ) (p : P) :
    EuclideanSpace ℂ (∀ v, D v) := WithLp.toLp 2 (fun i => ∏ v, localTensor v p (i v))

/-- The scalar product of the combined archimedean tensors is exactly the product of the
local terminal forms. This realizes `G_t(p,q)` in §13.2 as an actual Gram matrix. -/
theorem archGram_archProductVector (localTensor : ∀ v, P → D v → ℂ) (p q : P) :
    archGram (archProductVector localTensor) p q =
      ∏ v, residueInner (localTensor v p) (localTensor v q) := by
  rw [archGram, archProductVector, archProductVector, EuclideanSpace.inner_toLp_toLp]
  change (∑ i : ∀ v, D v, (∏ v, localTensor v q (i v)) * conj (∏ v, localTensor v p (i v))) = _
  simp only [residueInner]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => mul_comm _ _

variable {X R : Type*} [Fintype P] [Fintype R]

/-- The explicit formula with the local top forms displayed inside the coefficient matrix. -/
theorem mixedGramIntegrand_realPlaces (localTensor : ∀ v, P → D v → ℂ)
    (V : P → X → R → ℂ) (l : X) :
    mixedGramIntegrand (archProductVector localTensor) V l =
      (∑ p, ∑ q, (∏ v, residueInner (localTensor v p) (localTensor v q)) *
        residueInner (V p l) (V q l)).re := by
  simp only [mixedGramIntegrand, archGram_archProductVector]

end RealPlaces

section Orbital

variable {I : Type*}

/-- The coordinates of `a ⊗ b*`, with the first residue indexing the vector and the
second the Hermitian dual. -/
noncomputable def residueTensor (a b : I → ℂ) (r : I × I) : ℂ := a r.1 * conj (b r.2)

@[simp] theorem residueTensor_zero_left (b : I → ℂ) : residueTensor 0 b = 0 := by
  ext r
  simp [residueTensor]

@[simp] theorem residueTensor_zero_right (a : I → ℂ) : residueTensor a 0 = 0 := by
  ext r
  simp [residueTensor]

variable {P G : Type*} [Fintype P] [Fintype I] [Group G] [MeasurableSpace G]

/-- The finite orbital tensors of §10.4, with `test = W_Z` and the head densities
included in `density`. The data `w` supply the Weyl elements for the fixed heads. -/
noncomputable def residueOrbitalTensors (μ : Measure G) (test : G → I → ℂ)
    (density : P → ℝ) (w : P → G) (p : P) (l : G) : I × I → ℂ :=
  orbitalTensor μ test residueTensor (density p) (w p) l

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]

theorem mixedGramIntegrand_orbital_left_level (arch : P → A) (μ : Measure G)
    (test : G → I → ℂ) (density : P → ℝ) (w : P → G) (l k : G)
    (hk : ∀ y, test (k * y) = test y) :
    mixedGramIntegrand arch (residueOrbitalTensors μ test density w) (k * l) =
      mixedGramIntegrand arch (residueOrbitalTensors μ test density w) l := by
  apply mixedGramIntegrand_left_level
  intro p y
  exact orbitalTensor_left_level μ test residueTensor (density p) (w p) y k hk

theorem mixedGramIntegrand_orbital_right_level (arch : P → A) (μ : Measure G) [MeasurableMul G]
    [IsMulLeftInvariant μ] (test : G → I → ℂ) (density : P → ℝ) (w : P → G) (l k : G)
    (hcomm : ∀ p, Commute (w p) k) (hk : ∀ y, test (k * y) = test y) :
    mixedGramIntegrand arch (residueOrbitalTensors μ test density w) (l * k) =
      mixedGramIntegrand arch (residueOrbitalTensors μ test density w) l := by
  apply mixedGramIntegrand_right_level
  intro p y
  exact orbitalTensor_right_level_of_commute μ test residueTensor (density p) (w p) y k (hcomm p) hk

/-- The simultaneous compact-support bounds from the finite block elimination are enough
for the actual mixed Gram integrand to be a compactly supported step function. -/
theorem mixedGramIntegrand_orbital_step [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [BorelSpace G] (arch : P → A) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (test : G → I → ℂ) (density : P → ℝ) (w : P → G) (htest : IsLocallyConstant test)
    (hjoint : ∀ p, ∃ C : Set (G × G), IsCompact C ∧
      ∀ l y, test y ≠ 0 → test (l * (w p)⁻¹ * y) ≠ 0 → (l, y) ∈ C) :
    IsLocallyConstant (mixedGramIntegrand arch (residueOrbitalTensors μ test density w)) ∧
      HasCompactSupport (mixedGramIntegrand arch (residueOrbitalTensors μ test density w)) := by
  have hV (p : P) : IsLocallyConstant (residueOrbitalTensors μ test density w p) ∧
      HasCompactSupport (residueOrbitalTensors μ test density w p) := by
    obtain ⟨C, hC, hs⟩ := hjoint p
    obtain ⟨hloc, hcompact, _⟩ := orbitalTensor_step μ test residueTensor residueTensor_zero_left
      residueTensor_zero_right (density p) (w p) htest hC hs
    exact ⟨hloc, hcompact⟩
  exact mixedGramIntegrand_step _ _ (fun p => (hV p).1) (fun p => (hV p).2)

end Orbital

end LiuOrbitalStep
