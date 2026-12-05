import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.Compactness.Compact

/-! Compact-open localization of the nongraph vanishing in Liu §40.2.1. -/

namespace LiuNongraphCutoff

open scoped Matrix

variable {X : Type*} [TopologicalSpace X]

/-- Locally constant tests supported in a fixed set. For a compact set in
a Hausdorff local model, these are compactly supported Schwartz tests. -/
def Tests (K : Set X) : Submodule ℂ (LocallyConstant X ℂ) where
  carrier := {f | ∀ x ∉ K, f x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg x hx
    change f x + g x = 0
    rw [hf x hx, hg x hx, add_zero]
  smul_mem' := by
    intro a f hf x hx
    change a * f x = 0
    rw [hf x hx, mul_zero]

/-- Pointwise multiplication by a locally constant function preserves support. -/
def multiply {K : Set X} (a : LocallyConstant X ℂ) (f : Tests K) : Tests K :=
  ⟨a * f.1, fun x hx => by
    change a x * f.1 x = 0
    rw [f.2 x hx, mul_zero]⟩

/-- A compactly supported whole test vanishes under an invariant functional
if each support point has some locally constant multiplier different from one.
The multiplier may depend on the point. -/
theorem vanish_of_locally_constant_multipliers {K : Set X} (hK : IsCompact K)
    {I : Type*} (χ : I → LocallyConstant X ℂ)
    (hsep : ∀ x ∈ K, ∃ i : I, χ i x ≠ 1)
    (L : Tests K →ₗ[ℂ] ℂ) (hinv : ∀ i f, L (multiply (χ i) f) = L f)
    (f : Tests K) : L f = 0 := by
  classical
  let U (i : I) : Set X := {x | χ i x ≠ 1}
  have hU (i : I) : IsOpen (U i) := ((χ i).2.isClosed_fiber 1).isOpen_compl
  have hsub : K ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨i, hi⟩ := hsep x hx
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU hsub
  have vanish (t : Finset I) (g : Tests K)
      (hcover : ∀ x, g.1 x ≠ 0 → ∃ i ∈ t, χ i x ≠ 1) : L g = 0 := by
    induction t using Finset.induction_on generalizing g with
    | empty =>
      have hz : g = 0 := by
        apply Subtype.ext
        ext x
        change g.1 x = 0
        by_contra hn
        obtain ⟨i, hi, _⟩ := hcover x hn
        simp at hi
      rw [hz, map_zero]
    | insert i t _ ih =>
      let a := LocallyConstant.map (fun z : ℂ => (z - 1)⁻¹) (χ i)
      let b := LocallyConstant.map (fun z : ℂ => if z = 1 then (1 : ℂ) else 0) (χ i)
      let gi := multiply a g
      let gr := multiply b g
      have hre : g = multiply (χ i) gi - gi + gr := by
        apply Subtype.ext
        ext x
        change g.1 x =
          χ i x * ((χ i x - 1)⁻¹ * g.1 x) - (χ i x - 1)⁻¹ * g.1 x +
            (if χ i x = 1 then 1 else 0) * g.1 x
        by_cases he : χ i x = 1
        · simp [he]
        · rw [ite_eq_right he, zero_mul, add_zero, ← mul_assoc, ← sub_mul, ← sub_one_mul,
            mul_inv_cancel₀ (sub_ne_zero.mpr he), one_mul]
      have hrest (x : X) (hn : gr.1 x ≠ 0) : ∃ j ∈ t, χ j x ≠ 1 := by
        change (if χ i x = 1 then 1 else 0) * g.1 x ≠ 0 at hn
        have hi : χ i x = 1 := by
          by_contra he
          simp [he] at hn
        obtain ⟨j, hj, hjne⟩ := hcover x (by simpa [hi] using hn)
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (hjne hi).elim
        · exact ⟨j, hj, hjne⟩
      rw [hre, map_add, map_sub, hinv, sub_self, zero_add, ih gr hrest]
  refine vanish s f fun x hn => ?_
  have hx : x ∈ K := by
    by_contra hx
    exact hn (f.2 x hx)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs hx)
  obtain ⟨his, hix⟩ := Set.mem_iUnion.mp hi
  exact ⟨i, his, hix⟩

/-- Specialize the compact-support step to the actual split Schrödinger
multiplier on a rectangular matrix test. A left inverse of every occupied
matrix makes every nonzero transported first-source vector detectable. -/
theorem vanish_for_split_matrix_test {F m n : Type*} [Field F] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [TopologicalSpace (Matrix m n F)]
    {K : Set (Matrix m n F)} (hK : IsCompact K)
    (hLeftInv : ∀ X ∈ K, ∃ P : Matrix n m F, P * X = 1)
    {c : n → F} (hc : c ≠ 0) (ψ : F → ℂ) (hψ : ∃ a, ψ a ≠ 1)
    (hLoc : ∀ Z : m → F,
      IsLocallyConstant (fun X : Matrix m n F => ψ (Z ⬝ᵥ (X *ᵥ c))))
    (L : Tests K →ₗ[ℂ] ℂ)
    (hinv : ∀ (Z : m → F) f, L (multiply ⟨fun X => ψ (Z ⬝ᵥ (X *ᵥ c)), hLoc Z⟩ f) = L f)
    (f : Tests K) : L f = 0 := by
  refine vanish_of_locally_constant_multipliers hK
    (fun Z : m → F => ⟨fun X => ψ (Z ⬝ᵥ (X *ᵥ c)), hLoc Z⟩) ?_ L hinv f
  intro X hX
  obtain ⟨P, hP⟩ := hLeftInv X hX
  have hx : X *ᵥ c ≠ 0 := by
    intro hz
    apply hc
    calc
      c = (P * X) *ᵥ c := by rw [hP, Matrix.one_mulVec]
      _ = P *ᵥ (X *ᵥ c) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hz, Matrix.mulVec_zero]
  have hi : ∃ i : m, (X *ᵥ c) i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hi
  obtain ⟨a, ha⟩ := hψ
  let Z : m → F := Pi.single i (a / (X *ᵥ c) i)
  have hdot : Z ⬝ᵥ (X *ᵥ c) = a := by
    simp only [dotProduct, Z]
    rw [Finset.sum_eq_single i]
    · simp [div_mul_cancel₀ a hi]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  refine ⟨Z, ?_⟩
  change ψ (Z ⬝ᵥ (X *ᵥ c)) ≠ 1
  rw [hdot]
  exact ha

end LiuNongraphCutoff

#print axioms LiuNongraphCutoff.vanish_of_locally_constant_multipliers
#print axioms LiuNongraphCutoff.vanish_for_split_matrix_test
