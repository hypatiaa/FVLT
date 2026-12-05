import Mathlib

/-! Assemble compatible measured pivot charts and transport the assembled measure. -/

open Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace Liu.PivotGlue

variable {Y : Type*} [MeasurableSpace Y]

local notation "ι" => ℕ

/-- Use each chart only on points not already covered by an earlier chart. -/
noncomputable def assemble (U : ι → Set Y) (μ : ι → Measure Y) : Measure Y :=
  Measure.sum (fun i => (μ i).restrict (disjointed U i))

/-- Agreement on intersections implies that the assembly restricts to the original
measure on every chart. A chart cover need only contain the support of interest. -/
theorem assemble_restrict (U : ι → Set Y) (μ : ι → Measure Y)
    (hU : ∀ i, MeasurableSet (U i))
    (hoverlap : ∀ i j, (μ i).restrict (U i ∩ U j) = (μ j).restrict (U i ∩ U j))
    (j : ι) : (assemble U μ).restrict (U j) = (μ j).restrict (U j) := by
  have hD : ∀ i, MeasurableSet (disjointed U i) := MeasurableSet.disjointed hU
  ext1 s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, assemble, Measure.sum_apply _ (hs.inter (hU j))]
  simp only [Measure.restrict_apply (hs.inter (hU j))]
  let V (i : ι) := (s ∩ U j) ∩ disjointed U i
  have hV (i : ι) : MeasurableSet (V i) := (hs.inter (hU j)).inter (hD i)
  have hsub (i : ι) : V i ⊆ U i ∩ U j := by
    intro x hx
    exact ⟨disjointed_subset U i hx.2, hx.1.2⟩
  have he (i : ι) : μ i (V i) = μ j (V i) := by
    have h := congrArg (fun m : Measure Y => m (V i)) (hoverlap i j)
    simpa only [Measure.restrict_apply (hV i), inter_eq_left.mpr (hsub i)] using h
  change (∑' i, μ i (V i)) = μ j (s ∩ U j)
  have hpair : Pairwise (Disjoint on V) := by
    intro i k hik
    exact (disjoint_disjointed U hik).mono inter_subset_right inter_subset_right
  have hu : ⋃ i, V i = s ∩ U j := by
    change (⋃ i, (s ∩ U j) ∩ disjointed U i) = _
    rw [← inter_iUnion, iUnion_disjointed]
    exact inter_eq_left.mpr (inter_subset_right.trans (subset_iUnion U j))
  simp_rw [he]
  rw [← measure_iUnion hpair hV, hu]

/-- The assembly assigns zero mass to the complement of the chart cover. -/
theorem assemble_compl_null (U : ι → Set Y) (μ : ι → Measure Y)
    (hU : ∀ i, MeasurableSet (U i)) : assemble U μ (⋃ i, U i)ᶜ = 0 := by
  have hc : MeasurableSet (⋃ j, U j)ᶜ := (MeasurableSet.iUnion hU).compl
  rw [assemble, Measure.sum_apply _ hc]
  have hz (i : ι) : ((μ i).restrict (disjointed U i)) ((⋃ j, U j)ᶜ) = 0 := by
    rw [Measure.restrict_apply hc]
    have h : (⋃ j, U j)ᶜ ∩ disjointed U i = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hx.1 (mem_iUnion.mpr ⟨i, disjointed_subset U i hx.2⟩)
    rw [h, measure_empty]
  simp only [hz, tsum_zero]

/-- A measure is determined by its restrictions to a full measurable chart cover. -/
theorem eq_of_chart_restrictions (μ ν : Measure Y) (U : ι → Set Y)
    (hU : ∀ i, MeasurableSet (U i)) (hcover : ⋃ i, U i = univ)
    (he : ∀ i, μ.restrict (U i) = ν.restrict (U i)) : μ = ν := by
  ext1 A hA
  let V (i : ι) := A ∩ disjointed U i
  have hV (i : ι) : MeasurableSet (V i) := hA.inter (MeasurableSet.disjointed hU i)
  have hpair : Pairwise (Disjoint on V) := by
    intro i j hij
    exact (disjoint_disjointed U hij).mono inter_subset_right inter_subset_right
  have hcup : ⋃ i, V i = A := by
    change (⋃ i, A ∩ disjointed U i) = A
    rw [← inter_iUnion, iUnion_disjointed, hcover, inter_univ]
  have hpiece (i : ι) : μ (V i) = ν (V i) := by
    have hs : V i ⊆ U i := inter_subset_right.trans (disjointed_subset U i)
    have h := congrArg (fun m : Measure Y => m (V i)) (he i)
    simpa only [Measure.restrict_apply (hV i), inter_eq_left.mpr hs] using h
  rw [← hcup, measure_iUnion hpair hV, measure_iUnion hpair hV]
  simp_rw [hpiece]

/-- Transport the glued measure under a bijection that preserves the local gauges
where a source chart meets the inverse image of a target chart. -/
theorem map_assemble_eq (e : Y ≃ᵐ Y) (U : ι → Set Y) (μ : ι → Measure Y)
    (hU : ∀ i, MeasurableSet (U i)) (hcover : ⋃ i, U i = univ)
    (hoverlap : ∀ i j, (μ i).restrict (U i ∩ U j) = (μ j).restrict (U i ∩ U j))
    (htrans : ∀ i j,
      Measure.map e ((μ i).restrict (U i ∩ e ⁻¹' U j)) =
        (μ j).restrict (e '' (U i ∩ e ⁻¹' U j))) :
    Measure.map e (assemble U μ) = assemble U μ := by
  let W : ι × ι → Set Y := fun ij => e '' (U ij.1 ∩ e ⁻¹' U ij.2)
  have hW (ij : ι × ι) : MeasurableSet (W ij) :=
    e.measurableSet_image.mpr ((hU ij.1).inter (e.measurable (hU ij.2)))
  have hcov : ⋃ ij, W ij = univ := by
    ext y
    constructor
    · exact fun _ => mem_univ _
    · intro _
      have hx : e.symm y ∈ ⋃ i, U i := by rw [hcover]; trivial
      have hy : y ∈ ⋃ j, U j := by rw [hcover]; trivial
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨(i,j), e.symm y, ⟨hi, by simpa using hj⟩, e.apply_symm_apply y⟩
  -- Compare on the common refinement. This step uses disjoint measurable restrictions
  -- only to invoke uniqueness, via the countable-cover argument below.
  have hrestr (ij : ι × ι) : (Measure.map e (assemble U μ)).restrict (W ij) =
      (assemble U μ).restrict (W ij) := by
    have hpre : e ⁻¹' (W ij) = U ij.1 ∩ e ⁻¹' U ij.2 :=
      Set.preimage_image_eq _ e.injective
    have hsub : W ij ⊆ U ij.2 := by
      rintro _ ⟨x, hx, rfl⟩
      exact hx.2
    have hm : (Measure.map e (assemble U μ)).restrict (W ij) =
        Measure.map e ((assemble U μ).restrict (e ⁻¹' (W ij))) := by
      ext1 s hs
      rw [Measure.restrict_apply hs, Measure.map_apply e.measurable (hs.inter (hW ij)),
        Measure.map_apply e.measurable hs, Measure.restrict_apply (e.measurable hs)]
      rfl
    rw [hm, hpre]
    have hleft : (assemble U μ).restrict (U ij.1 ∩ e ⁻¹' U ij.2) =
        (μ ij.1).restrict (U ij.1 ∩ e ⁻¹' U ij.2) := by
      calc
        _ = ((assemble U μ).restrict (U ij.1)).restrict (U ij.1 ∩ e ⁻¹' U ij.2) :=
          (restrict_restrict_of_subset inter_subset_left).symm
        _ = _ := by rw [assemble_restrict U μ hU hoverlap,
                          restrict_restrict_of_subset inter_subset_left]
    rw [hleft, htrans]
    symm
    calc
      _ = ((assemble U μ).restrict (U ij.2)).restrict (W ij) :=
        (restrict_restrict_of_subset hsub).symm
      _ = _ := by rw [assemble_restrict U μ hU hoverlap, restrict_restrict_of_subset hsub]
  -- Re-index the common refinement by naturals for the restriction uniqueness theorem.
  obtain ⟨f, hf⟩ := exists_surjective_nat (ι × ι)
  refine eq_of_chart_restrictions _ _ (fun n => W (f n)) (fun n => hW _) ?_ (fun n => hrestr _)
  rwa [hf.iUnion_comp W]

#print axioms assemble_restrict
#print axioms assemble_compl_null
#print axioms map_assemble_eq

end Liu.PivotGlue
