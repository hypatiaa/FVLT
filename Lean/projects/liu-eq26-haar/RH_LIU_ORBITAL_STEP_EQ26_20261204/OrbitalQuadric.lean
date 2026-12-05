import OrbitalStepExtension
import OrbitalTensor

/-! Descending the compact average and extending it from the last-vector quadric. -/

open Set Function Topology MeasureTheory MeasureTheory.Measure

namespace LiuOrbitalStep

/-- A continuous orbit map with a continuous local section around every orbit point is a
quotient map. In Liu's construction the two-reflection formula supplies these sections. -/
theorem quotientMap_of_local_sections {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (q : X → Y) (hq : Continuous q)
    (hsection : ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
      ∃ s : U → X, Continuous s ∧ ∀ u : U, q (s u) = u) : IsQuotientMap q := by
  refine ⟨IsCoinducing.of_isOpen_preimage_iff_isOpen (fun t => ⟨?_, fun ht => ht.preimage hq⟩), ?_⟩
  · intro ht
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨U, hU, hyU, s, hs, hs'⟩ := hsection y
    let V : Set U := s ⁻¹' (q ⁻¹' t)
    have hVo : IsOpen (((↑) : U → Y) '' V) := hU.isOpenMap_subtype_val V (ht.preimage hs)
    have hyV : (⟨y, hyU⟩ : U) ∈ V := by
      change q (s ⟨y, hyU⟩) ∈ t
      rwa [hs']
    refine Filter.mem_of_superset (hVo.mem_nhds ⟨⟨y, hyU⟩, hyV, rfl⟩) ?_
    rintro _ ⟨u, hu, rfl⟩
    change q (s u) ∈ t at hu
    rwa [hs'] at hu
  · intro y
    obtain ⟨U, -, hyU, s, -, hs⟩ := hsection y
    exact ⟨s ⟨y, hyU⟩, hs _⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [WeaklyLocallyCompactSpace G]

omit [WeaklyLocallyCompactSpace G] in
/-- The integrand of the stabilizer average is integrable for each lift. -/
theorem integrable_orbitIntegrand (H : Subgroup G) [MeasurableSpace H] [BorelSpace H]
    (hH : IsClosed (H : Set G)) (ν : Measure H) [IsFiniteMeasureOnCompacts ν]
    (B : G → ℝ) (hB : IsLocallyConstant B) (hbc : HasCompactSupport B) (l : G) :
    Integrable (fun h : H => B ((h : G) * l)) ν := by
  have he := (Homeomorph.mulRight l).isClosedEmbedding.comp hH.isClosedEmbedding_subtypeVal
  exact (hB.continuous.comp he.continuous).integrable_of_hasCompactSupport
    (hbc.comp_isClosedEmbedding he)

/-- For `l` in a compact neighborhood, only `h` in a compact part of the closed stabilizer can
have `B (h * l) ≠ 0`. This proves local constancy of the `H`-average even when `H` is noncompact. -/
theorem orbitIntegral_isLocallyConstant (H : Subgroup G) [MeasurableSpace H]
    (hH : IsClosed (H : Set G)) (ν : Measure H) (B : G → ℝ)
    (hB : IsLocallyConstant B) (hbc : HasCompactSupport B) :
    IsLocallyConstant (orbitIntegral H ν B) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro l
  obtain ⟨L, hLc, hlL⟩ := exists_compact_mem_nhds l
  let A : Set G := interior L
  have hlA : l ∈ A := mem_interior_iff_mem_nhds.mpr hlL
  let C : Set G := (fun p : G × G => p.1 * p.2⁻¹) '' (tsupport B ×ˢ L)
  have hCc : IsCompact C := (hbc.prod hLc).image (continuous_fst.mul continuous_snd.inv)
  have hCc' : IsCompact (((↑) : H → G) ⁻¹' C) :=
    hH.isClosedEmbedding_subtypeVal.isCompact_preimage hCc
  have hlocal : IsLocallyConstant (fun x : A => orbitIntegral H ν B x) := by
    apply isLocallyConstant_integral_of_uniform_support ν
      (fun p : A × H => B ((p.2 : G) * (p.1 : G)))
    · exact hB.comp_continuous
        ((continuous_subtype_val.comp continuous_snd).mul
          (continuous_subtype_val.comp continuous_fst))
    · exact hCc'
    · intro x h hn
      by_contra hnz
      exact hn ⟨((h : G) * (x : G), (x : G)),
        ⟨subset_closure hnz, interior_subset x.property⟩, by simp [mul_assoc]⟩
  obtain ⟨V, hVo, hlV, hV⟩ := hlocal.exists_open ⟨l, hlA⟩
  refine ⟨((↑) : A → G) '' V, isOpen_interior.isOpenMap_subtype_val V hVo,
    ⟨⟨l, hlA⟩, hlV, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact hV u hu

/-- For the stabilized last-vector orbit, compactness and nonnegativity of the Gram integrand
pass to the descended quadric test. The quotient-map premise is the local-section step. -/
theorem exists_quadric_orbit_test {A : Type*} [MulAction G A] [TopologicalSpace A] [T2Space A]
    {Q : Set A} (H : Subgroup G) [MeasurableSpace H] [MeasurableMul H]
    (hH : IsClosed (H : Set G)) (ν : Measure H) [IsMulRightInvariant ν]
    (z : A) (hstab : ∀ g : G, g ∈ H ↔ g • z = z)
    (q : G → Q) (hq : IsQuotientMap q) (hqval : ∀ l, (q l : A) = l⁻¹ • z)
    (B : G → ℝ) (hB : IsLocallyConstant B) (hbc : HasCompactSupport B)
    (hbpos : ∀ l, 0 ≤ B l) :
    ∃ Ψ : Q → ℝ, IsLocallyConstant Ψ ∧ HasCompactSupport Ψ ∧ (∀ e, 0 ≤ Ψ e) ∧
      ∀ l, Ψ (q l) = orbitIntegral H ν B l := by
  classical
  let lift : Q → G := fun e => Classical.choose (hq.surjective e)
  have hLift (e : Q) : q (lift e) = e := Classical.choose_spec (hq.surjective e)
  let Ψ : Q → ℝ := fun e => orbitIntegral H ν B (lift e)
  have hΨ (l : G) : Ψ (q l) = orbitIntegral H ν B l := by
    apply orbitIntegral_lift_independent H ν B z hstab l (lift (q l))
    simpa only [hqval] using congrArg Subtype.val (hLift (q l))
  have hsupport : support Ψ ⊆ q '' tsupport B := by
    intro e he
    by_contra hn
    apply he
    unfold Ψ orbitIntegral
    have eq : (fun h : H => B ((h : G) * lift e)) = fun _ => 0 := by
      funext h
      by_contra hne
      have same : q ((h : G) * lift e) = e := by
        apply Eq.trans _ (hLift e)
        apply Subtype.ext
        rw [hqval, hqval, mul_inv_rev, mul_smul]
        exact congrArg ((lift e)⁻¹ • ·) ((hstab _).mp h⁻¹.property)
      exact hn ⟨_, subset_closure hne, same⟩
    rw [eq, integral_zero]
  have hc : IsCompact (q '' tsupport B) := hbc.image hq.continuous
  refine ⟨Ψ, ?_, hc.of_isClosed_subset isClosed_closure (closure_minimal hsupport hc.isClosed),
    fun e => integral_nonneg (fun h => hbpos ((h : G) * lift e)), hΨ⟩
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro a
  apply hq.isCoinducing.isOpen_preimage.mp
  change IsOpen {l | Ψ (q l) = a}
  have hlocal := orbitIntegral_isLocallyConstant H hH ν B hB hbc
  simpa only [hΨ] using hlocal.isOpen_fiber a

/-- Assemble the averaged last-vector test and its compact invariant ambient extension. -/
theorem exists_ambient_orbit_test {A K : Type*} [MulAction G A] [TopologicalSpace A] [T2Space A]
    [WeaklyLocallyCompactSpace A] [ZeroDimensionalSpace A] [Group K] [TopologicalSpace K]
    [CompactSpace K] [MulAction K A] [ContinuousSMul K A]
    {Q : Set A} (hQ : IsClosed Q) (H : Subgroup G) [MeasurableSpace H] [MeasurableMul H]
    (hH : IsClosed (H : Set G)) (ν : Measure H) [IsMulRightInvariant ν]
    (z : A) (hstab : ∀ g : G, g ∈ H ↔ g • z = z)
    (q : G → Q) (hq : IsQuotientMap q) (hqval : ∀ l, (q l : A) = l⁻¹ • z)
    (ι : K → G) (hι : ∀ (k : K) (e : A), ι k • e = k • e)
    (B : G → ℝ) (hB : IsLocallyConstant B) (hbc : HasCompactSupport B)
    (hbpos : ∀ l, 0 ≤ B l) (hbinv : ∀ (k : K) l, B (l * (ι k)⁻¹) = B l) :
    ∃ F : A → ℝ, IsLocallyConstant F ∧ HasCompactSupport F ∧ (∀ e, 0 ≤ F e) ∧
      (∀ (k : K) e, F (k • e) = F e) ∧ ∀ l, F (q l) = orbitIntegral H ν B l := by
  obtain ⟨Ψ, hΨloc, hΨc, hΨpos, hΨ⟩ :=
    exists_quadric_orbit_test H hH ν z hstab q hq hqval B hB hbc hbpos
  have hshift (k : K) (l : G) : (q (l * (ι k)⁻¹) : A) = k • (q l : A) := by
    rw [hqval, hqval, mul_inv_rev, inv_inv, mul_smul, hι]
  have hK (k : K) (x : Q) : k • (x : A) ∈ Q := by
    obtain ⟨l, rfl⟩ := hq.surjective x
    rw [← hshift k l]
    exact (q _).property
  have hΨinv (k : K) (x : Q) : Ψ ⟨k • (x : A), hK k x⟩ = Ψ x := by
    obtain ⟨l, rfl⟩ := hq.surjective x
    have eq : (⟨k • (q l : A), hK k (q l)⟩ : Q) = q (l * (ι k)⁻¹) :=
      Subtype.ext (hshift k l).symm
    rw [eq, hΨ, hΨ, orbitIntegral_right_level H ν B l (ι k)⁻¹ (hbinv k)]
  obtain ⟨F, hFloc, hFc, hFpos, hFinv, hF⟩ :=
    exists_invariant_compact_step_extension hQ hK Ψ hΨloc hΨc hΨpos hΨinv
  exact ⟨F, hFloc, hFc, hFpos, hFinv, fun l => (hF (q l)).trans (hΨ l)⟩

#print axioms quotientMap_of_local_sections
#print axioms integrable_orbitIntegrand
#print axioms orbitIntegral_isLocallyConstant
#print axioms exists_quadric_orbit_test
#print axioms exists_ambient_orbit_test

end LiuOrbitalStep
