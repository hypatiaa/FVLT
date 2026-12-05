import Mathlib

/-! Localize a compact weighted norm test to regular pivots and assemble their densities. -/

open Filter Function MeasureTheory Set
open scoped Topology

namespace Liu.WeightedHaar

section Localize

variable {Y A : Type*} [TopologicalSpace Y] [TopologicalSpace A] [T2Space A]

/-- A compact test can be restricted to the open regular locus near a represented norm
value. The compact complement has closed norm image and misses that value. -/
theorem support_near_fibre_in_regular_locus (Q : Y → A) (hQ : Continuous Q)
    (S U : Set Y) (hS : IsCompact S) (hU : IsOpen U) (β : A)
    (hregular : ∀ y ∈ S, Q y = β → y ∈ U) :
    ∃ V : Set A, IsOpen V ∧ β ∈ V ∧ S ∩ Q ⁻¹' V ⊆ U := by
  let E := Q '' (S \ U)
  have hE : IsClosed E := (hS.diff hU).image hQ |>.isClosed
  refine ⟨Eᶜ, hE.isOpen_compl, ?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy.2 (hregular y hy.1 rfl)
  · intro y hy
    by_contra hn
    exact hy.2 ⟨y, ⟨hy.1, hn⟩, rfl⟩

end Localize

section CompactCharts

variable {Y P : Type*} [TopologicalSpace Y] [T2Space Y] [ZeroDimensionalSpace Y]

/-- Refine an open chart cover of the compact-open part of the test into finitely many
disjoint compact-open pieces. Each piece remembers the pivot chart that covers it. -/
theorem compact_open_pivot_partition (S : Set Y) (hS : IsCompact S) (hSo : IsOpen S)
    (U : P → Set Y) (hU : ∀ p, IsOpen (U p)) (hcover : S ⊆ ⋃ p, U p) :
    ∃ s : Finset S, ∃ pivot : s → P, ∃ C : s → Set Y,
      (∀ i, IsClopen (C i) ∧ IsCompact (C i) ∧ C i ⊆ S ∩ U (pivot i)) ∧
      S ⊆ ⋃ i, C i ∧ (Set.univ : Set s).PairwiseDisjoint C := by
  classical
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  choose p hp using fun x : S => mem_iUnion.mp (hcover x.property)
  choose D hD using fun x : S => exists_isClopen_mem_of_isOpen
    ((hU (p x)).preimage continuous_subtype_val) (show x ∈ Subtype.val ⁻¹' U (p x) from hp x)
  have hDcover : (Set.univ : Set S) ⊆ ⋃ x, D x := fun x _ =>
    mem_iUnion.mpr ⟨x, (hD x).2.1⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover D (fun x => (hD x).1.isOpen) hDcover
  have hs' : (Set.univ : Set S) ⊆ ⋃ i : s, D i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨his, hix⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, his⟩, hix⟩
  obtain ⟨C, hC, _, hsub, hsc, hdis⟩ := exists_clopen_partition_of_clopen_cover
    (I := s) (Z := fun _ => ∅) (D := fun i => D i)
    (fun _ => isClosed_empty) (fun i => (hD i).1) (fun _ => empty_subset _) (by
      intro i _ j _ _
      simp)
  refine ⟨s, fun i => p i, fun i => Subtype.val '' C i, ?_, ?_, ?_⟩
  · intro i
    have hc : IsCompact (Subtype.val '' C i) := (hC i).isClosed.isCompact.image continuous_subtype_val
    refine ⟨⟨hc.isClosed, ?_⟩, hc, ?_⟩
    · exact (hSo.isOpenEmbedding_subtypeVal.isOpenMap _ (hC i).isOpen)
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨y.property, (hD i).2.2 (hsub i hy)⟩
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hsc (hs' (show (⟨y, hy⟩ : S) ∈ Set.univ from trivial)))
    exact mem_iUnion.mpr ⟨i, ⟨⟨y, hy⟩, hi, rfl⟩⟩
  · intro i _ j _ hij
    change Disjoint (Subtype.val '' C i) (Subtype.val '' C j)
    rw [Set.disjoint_left]
    intro y hiy hjy
    obtain ⟨yi, hi, rfl⟩ := hiy
    obtain ⟨yj, hj, he⟩ := hjy
    have he' : yj = yi := Subtype.ext he
    exact (Set.disjoint_left.mp (hdis trivial trivial hij)) hi (he' ▸ hj)

/-- The compact-open restriction of the original step weight near a regular norm value
has a finite, disjoint chart partition whose pieces preserve the original weights. -/
theorem compact_step_regular_partition {A : Type*} [TopologicalSpace A] [T2Space A]
    [ZeroDimensionalSpace A] (F : Y → ℂ) (hF : IsLocallyConstant F) (hK : HasCompactSupport F)
    (Q : Y → A) (hQ : Continuous Q) (β : A) (U : P → Set Y) (hU : ∀ p, IsOpen (U p))
    (hregular : ∀ y ∈ support F, Q y = β → y ∈ ⋃ p, U p) :
    ∃ V : Set A, IsClopen V ∧ β ∈ V ∧
      ∃ s : Finset (↥(support F ∩ Q ⁻¹' V)), ∃ pivot : s → P, ∃ C : s → Set Y,
      (∀ i, IsClopen (C i) ∧ IsCompact (C i) ∧ C i ⊆ (support F ∩ Q ⁻¹' V) ∩ U (pivot i)) ∧
      (support F ∩ Q ⁻¹' V) ⊆ ⋃ i, C i ∧ (Set.univ : Set s).PairwiseDisjoint C := by
  have hs : IsClopen (support F) := (hF.isClopen_fiber 0).compl
  have hc : IsCompact (support F) := hK.isCompact.of_isClosed_subset hs.isClosed (subset_tsupport F)
  obtain ⟨W, hW, hβ, hsub⟩ := support_near_fibre_in_regular_locus Q hQ (support F)
    (⋃ p, U p) hc (isOpen_iUnion hU) β hregular
  obtain ⟨V, hV, hβV, hVW⟩ := exists_isClopen_mem_of_isOpen hW hβ
  refine ⟨V, hV, hβV, compact_open_pivot_partition _ ?_ ?_ U hU ?_⟩
  · exact hc.inter_right (hV.isClosed.preimage hQ)
  · exact hs.isOpen.inter (hV.isOpen.preimage hQ)
  · exact (inter_subset_inter_right _ (preimage_mono hVW)).trans hsub

end CompactCharts

section WeightedCharts

variable {Y A P : Type*} [MeasurableSpace Y] [MeasurableSpace A]

/-- The weighted pushforwards of finitely many charts add on each norm cylinder. The
test decomposition need only hold above that cylinder. -/
theorem weighted_hpush_finset (μ : Measure Y) (ν : Measure A) (Q : Y → A)
    (I : Set A) (points : Finset P) (F : Y → ℂ) (Fpart : P → Y → ℂ)
    (g : P → A → ℂ) (hI : MeasurableSet (Q ⁻¹' I))
    (hpiece : ∀ i ∈ points, IntegrableOn (Fpart i) (Q ⁻¹' I) μ)
    (hdensity : ∀ i ∈ points, IntegrableOn (g i) I ν)
    (hsum : EqOn F (fun y => ∑ i ∈ points, Fpart i y) (Q ⁻¹' I))
    (hchart : ∀ i ∈ points, (∫ y in Q ⁻¹' I, Fpart i y ∂μ) = ∫ a in I, g i a ∂ν) :
    (∫ y in Q ⁻¹' I, F y ∂μ) = ∫ a in I, (∑ i ∈ points, g i a) ∂ν := by
  calc
    _ = ∫ y in Q ⁻¹' I, (∑ i ∈ points, Fpart i y) ∂μ := setIntegral_congr_fun hI hsum
    _ = ∑ i ∈ points, ∫ y in Q ⁻¹' I, Fpart i y ∂μ := integral_finsetSum points hpiece
    _ = ∑ i ∈ points, ∫ a in I, g i a ∂ν := Finset.sum_congr rfl hchart
    _ = _ := (integral_finsetSum points hdensity).symm

variable [TopologicalSpace A]

omit [MeasurableSpace A] in
/-- Local constancy near a represented value survives the finite chart sum. -/
theorem eventually_constant_chart_sum (points : Finset P) (g : P → A → ℂ) (β : A)
    (hg : ∀ i ∈ points, ∀ᶠ a in 𝓝 β, g i a = g i β) :
    ∀ᶠ a in 𝓝 β, (∑ i ∈ points, g i a) = ∑ i ∈ points, g i β := by
  classical
  induction points using Finset.induction_on with
  | empty => simp
  | insert j points hj ih =>
    have hrest := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    filter_upwards [hg j (Finset.mem_insert_self j points), hrest] with a ha hrest
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ha, hrest]

end WeightedCharts

#print axioms support_near_fibre_in_regular_locus
#print axioms compact_open_pivot_partition
#print axioms compact_step_regular_partition
#print axioms weighted_hpush_finset
#print axioms eventually_constant_chart_sum

end Liu.WeightedHaar
