import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Compactness.Compact
import Mathlib.Basic.Real.Basic

/-! Compact invariant extension of the last-vector test in Liu §§10.4 and 13.2. -/

open Set Function Filter Topology

namespace LiuOrbitalStep

variable {X K : Type*} [TopologicalSpace X] [T2Space X]
  [Group K] [TopologicalSpace K] [CompactSpace K] [MulAction K X] [ContinuousSMul K X]

private def saturated (U : Set X) : Set X :=
  ⋃ k : K, (fun x : X => k • x) '' U

omit [TopologicalSpace X] [T2Space X] [TopologicalSpace K] [CompactSpace K] [ContinuousSMul K X] in
private theorem mem_saturated_iff {U : Set X} {x : X} :
    x ∈ saturated (K := K) U ↔ ∃ k : K, ∃ y ∈ U, k • y = x := by
  simp [saturated]

omit [TopologicalSpace X] [T2Space X] [TopologicalSpace K] [CompactSpace K] [ContinuousSMul K X] in
private theorem smul_mem_saturated_iff (U : Set X) (k : K) (x : X) :
    k • x ∈ saturated (K := K) U ↔ x ∈ saturated (K := K) U := by
  simp only [mem_saturated_iff]
  constructor
  · rintro ⟨a, y, hy, eq⟩
    refine ⟨k⁻¹ * a, y, hy, ?_⟩
    rw [mul_smul, eq, inv_smul_smul]
  · rintro ⟨a, y, hy, rfl⟩
    exact ⟨k * a, y, hy, mul_smul k a y⟩

omit [T2Space X] in
private theorem saturated_isCompact {U : Set X} (hU : IsCompact U) :
    IsCompact (saturated (K := K) U) := by
  have eq : saturated (K := K) U =
      (fun z : K × X => z.1 • z.2) '' ((univ : Set K) ×ˢ U) := by
    ext x
    simp only [mem_saturated_iff, mem_image, Prod.exists, mem_prod, mem_univ, true_and]
  rw [eq]
  exact (isCompact_univ.prod hU).image (continuous_fst.smul continuous_snd)

omit [T2Space X] [CompactSpace K] in
private theorem saturated_isOpen {U : Set X} (hU : IsOpen U) :
    IsOpen (saturated (K := K) U) := by
  apply isOpen_iUnion
  intro k
  have eq : (fun x : X => k • x) '' U = (fun x : X => k⁻¹ • x) ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [mem_preimage, inv_smul_smul] using hy
    · intro hx
      exact ⟨k⁻¹ • x, hx, smul_inv_smul k x⟩
  rw [eq]
  exact hU.preimage (continuous_const.smul continuous_id)

omit [T2Space X] in
private theorem exists_compactOpen_within [WeaklyLocallyCompactSpace X] [ZeroDimensionalSpace X]
    {x : X} {U : Set X} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ C : Set X, IsCompact C ∧ IsOpen C ∧ x ∈ C ∧ C ⊆ U := by
  obtain ⟨L, hL, hxL⟩ := exists_compact_mem_nhds x
  obtain ⟨C, hC, hxC, hsub⟩ :=
    exists_isClopen_mem_of_isOpen (hU.inter isOpen_interior)
      (show x ∈ U ∩ interior L from ⟨hx, mem_interior_iff_mem_nhds.mpr hxL⟩)
  exact ⟨C, hL.of_isClosed_subset hC.1 (fun _ hy => interior_subset (hsub hy).2),
    hC.2, hxC, fun _ hy => (hsub hy).1⟩

omit [T2Space X] in
private theorem step_ite (U : Set X) [DecidablePred (· ∈ U)] (hU : IsClopen U) (a : ℝ) {g : X → ℝ}
    (hg : IsLocallyConstant g) : IsLocallyConstant (U.piecewise (fun _ => a) g) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : x ∈ U
  · filter_upwards [hU.2.mem_nhds hx] with y hy
    simp [piecewise, hx, (show y ∈ U from hy)]
  · filter_upwards [hU.1.isOpen_compl.mem_nhds (show x ∈ Uᶜ from hx), hg.eventually_eq x]
      with y hy hgy
    simp [piecewise, hx, (show y ∉ U from hy), hgy]

omit [TopologicalSpace K] [CompactSpace K] [ContinuousSMul K X] in
private theorem glue_finite_steps {S : Set X} (f : S → ℝ) (hf : ∀ x, 0 ≤ f x)
    (U : S → Set X) (hc : ∀ i, IsCompact (U i)) (ho : ∀ i, IsOpen (U i))
    (hk : ∀ i (k : K) x, k • x ∈ U i ↔ x ∈ U i)
    (hval : ∀ i (x : S), (x : X) ∈ U i → f x = f i) (I : Finset S) :
    ∃ g : X → ℝ, IsLocallyConstant g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ (k : K) x, g (k • x) = g x) ∧
      support g ⊆ (⋃ i ∈ I, U i) ∧
      ∀ x : S, (x : X) ∈ (⋃ i ∈ I, U i) → g x = f x := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun _ => le_rfl, fun _ _ => rfl, by simp, by simp⟩
    rw [IsLocallyConstant.iff_eventually_eq]
    exact fun _ => Filter.Eventually.of_forall (fun _ => rfl)
  | @insert i I hi ih =>
    obtain ⟨g, hg, hpos, hinv, hsupp, hagree⟩ := ih
    refine ⟨(U i).piecewise (fun _ => f i) g, step_ite _ ⟨(hc i).isClosed, ho i⟩ _ hg,
      ?_, ?_, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ U i <;> simp [piecewise, hx, hf, hpos]
    · intro k x
      simp [piecewise, hk, hinv]
    · intro x hx
      by_cases hxi : x ∈ U i
      · exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self _ _, hxi⟩
      · have hxg : x ∈ support g := by simpa [mem_support, piecewise, hxi] using hx
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hsupp hxg)
        exact mem_iUnion₂.mpr ⟨j, Finset.mem_insert_of_mem hj, hxj⟩
    · intro x hx
      by_cases hxi : (x : X) ∈ U i
      · simp [piecewise, hxi, hval i x hxi]
      · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
        have hj' : j ∈ I := (Finset.mem_insert.mp hj).resolve_left (by rintro rfl; exact hxi hxj)
        simpa [piecewise, hxi] using hagree x (mem_iUnion₂.mpr ⟨j, hj', hxj⟩)

/-- Extend a nonnegative local step test on the closed quadric. Saturating the compact-open
patches under the compact level group makes the extension invariant without changing its
values on the quadric. -/
theorem exists_invariant_compact_step_extension [WeaklyLocallyCompactSpace X]
    [ZeroDimensionalSpace X] {S : Set X} (hS : IsClosed S)
    (hK : ∀ (k : K) (x : S), k • (x : X) ∈ S)
    (f : S → ℝ) (hf : IsLocallyConstant f) (hfc : HasCompactSupport f)
    (hfpos : ∀ x, 0 ≤ f x)
    (hfinv : ∀ (k : K) (x : S), f ⟨k • (x : X), hK k x⟩ = f x) :
    ∃ F : X → ℝ, IsLocallyConstant F ∧ HasCompactSupport F ∧ (∀ x, 0 ≤ F x) ∧
      (∀ (k : K) x, F (k • x) = F x) ∧ ∀ x : S, F x = f x := by
  classical
  have patches (i : S) : ∃ U : Set X, IsCompact U ∧ IsOpen U ∧ (i : X) ∈ U ∧
      (∀ (k : K) x, k • x ∈ U ↔ x ∈ U) ∧
      ∀ x : S, (x : X) ∈ U → f x = f i := by
    let O := (((↑) : S → X) '' {y : S | f y ≠ f i})ᶜ
    have hO : IsOpen O :=
      (hS.isClosedMap_subtype_val _ (hf.isOpen_fiber (f i)).isClosed_compl).isOpen_compl
    have hiO : (i : X) ∈ O := by
      rintro ⟨j, hj, eq⟩
      exact hj (congrArg f (Subtype.ext eq))
    obtain ⟨C, hCc, hCo, hiC, hCO⟩ := exists_compactOpen_within hO hiO
    refine ⟨saturated (K := K) C, saturated_isCompact hCc, saturated_isOpen hCo,
      mem_saturated_iff.mpr ⟨1, i, hiC, one_smul K _⟩, smul_mem_saturated_iff C, ?_⟩
    intro x hx
    obtain ⟨k, y, hy, heq⟩ := mem_saturated_iff.mp hx
    have ey : k⁻¹ • (x : X) = y := by rw [← heq, inv_smul_smul]
    let yS : S := ⟨k⁻¹ • (x : X), hK k⁻¹ x⟩
    have hyCO : (yS : X) ∈ O := by simpa only [yS, ey] using hCO hy
    have hyf : f yS = f i := by
      by_contra hn
      exact hyCO ⟨yS, hn, rfl⟩
    exact (hfinv k⁻¹ x).symm.trans hyf
  choose U hUc hUo hUi hUk hUval using patches
  have hcover : ((↑) : S → X) '' tsupport f ⊆ ⋃ i, U i := by
    rintro _ ⟨i, -, rfl⟩
    exact mem_iUnion.mpr ⟨i, hUi i⟩
  obtain ⟨I, hI⟩ := (hfc.image continuous_subtype_val).elim_finite_subcover U hUo hcover
  obtain ⟨g, hg, hpos, hinv, hsupp, hagree⟩ := glue_finite_steps f hfpos U hUc hUo hUk hUval I
  have hcompact : IsCompact (⋃ i ∈ I, U i) := I.finite_toSet.isCompact_biUnion fun i _ => hUc i
  refine ⟨g, hg, hcompact.of_isClosed_subset isClosed_closure ?_, hpos, hinv, ?_⟩
  · exact closure_minimal hsupp hcompact.isClosed
  · intro x
    by_cases hx : (x : X) ∈ ⋃ i ∈ I, U i
    · exact hagree x hx
    · have hfg : f x = 0 := by
        by_contra hne
        exact hx (hI ⟨x, subset_closure hne, rfl⟩)
      have hgg : g x = 0 := by
        by_contra hne
        exact hx (hsupp hne)
      rw [hfg, hgg]

#print axioms exists_invariant_compact_step_extension

end LiuOrbitalStep
