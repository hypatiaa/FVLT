import SplitPivotGaugeAssembly
import ScalarNormShell
import NonsplitUnitaryHaar

/-! A split place supplies the actual normalized pivot gauge on the nonzero
fibre and its invariance under the right action of an inverse orbit. -/

open Function Filter Matrix MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal

namespace Liu.SplitTopPlace

open Liu.FloorHaar Liu.SplitPivotNull

set_option linter.overlappingInstances false

variable {K : Type*} [NontriviallyNormedField K] [LocallyCompactSpace K] [ProperSpace K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

/-- The scalar Haar character of a family of units can be read by measuring
the inverse images of one compact ball. This also gives its measurability
from the measurability of the underlying field-valued family. -/
theorem measurable_inv_modulus {X : Type*} [MeasurableSpace X]
    (μ : Measure K) [μ.IsAddHaarMeasure] [Regular μ] [SigmaFinite μ]
    (u : X → Kˣ) (hu : Measurable fun x => (u x : K)) :
    Measurable fun x => distribHaarChar K (u x)⁻¹ := by
  let B := Metric.closedBall (0 : K) 1
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hpos : μ B ≠ 0 :=
    (measure_pos_of_mem_nhds μ (Metric.closedBall_mem_nhds (0 : K) zero_lt_one)).ne'
  have hfin : μ B ≠ ⊤ := (isCompact_closedBall (0 : K) 1).measure_lt_top.ne
  let C : Set (X × K) := (fun p => (u p.1 : K) * p.2) ⁻¹' B
  have hC : MeasurableSet C := ((hu.comp measurable_fst).mul measurable_snd) hB
  have hm : Measurable fun x => (μ (Prod.mk x ⁻¹' C) * (μ B)⁻¹).toNNReal :=
    ((measurable_measure_prodMk_left hC).mul_const _).ennreal_toNNReal
  convert hm using 1
  funext x
  have hmap : Measure.map (fun s : K => (u x : K) * s) μ =
      distribHaarChar K (u x)⁻¹ • μ := by
    simpa only [add_zero] using Liu.WeightedHaar.map_affine_haar μ (u x) 0
  change distribHaarChar K (u x)⁻¹ =
    (μ ((fun s : K => (u x : K) * s) ⁻¹' B) * (μ B)⁻¹).toNNReal
  have hf : Measurable (fun s : K => (u x : K) * s) := measurable_id.const_mul _
  rw [← Measure.map_apply hf hB, hmap, Measure.smul_apply]
  change _ = (((distribHaarChar K (u x)⁻¹ : ℝ≥0∞) * μ B) * (μ B)⁻¹).toNNReal
  rw [mul_assoc, ENNReal.mul_inv_cancel hpos hfin, mul_one, ENNReal.toNNReal_coe]

omit [LocallyCompactSpace K] in
/-- In a unit-ratio shell the split normalization preserves each compact
zero-centred ball in the vector–covector coordinates. -/
theorem sigmaFinite_normalizedSplit {m : ℕ}
    (μ : Measure K) [μ.IsAddHaarMeasure] [SigmaFinite μ] (β : K) (I : Set K)
    (hunit : ∀ s ∈ I, ‖β / s‖ = 1) (w : ℝ≥0∞) (hw : w ≠ ⊤) :
    SigmaFinite (w • Measure.map (splitShellNormalize β)
      ((ambientHaar μ m).restrict (splitShellNorm ⁻¹' I))) := by
  let N : Point K m → Point K m := splitShellNormalize β
  let B (j : ℕ) := Metric.closedBall (0 : Point K m) j
  have hm : Measurable N := measurable_splitShellNormalize β
  refine ⟨⟨⟨B, (fun _ => trivial), ?_, Metric.iUnion_closedBall_nat (0 : Point K m)⟩⟩⟩
  intro j
  have hB : MeasurableSet (B j) := Metric.isClosed_closedBall.measurableSet
  rw [Measure.smul_apply, Measure.map_apply hm hB, Measure.restrict_apply (hm hB)]
  change w * ambientHaar μ m (N ⁻¹' B j ∩ splitShellNorm ⁻¹' I) < ⊤
  have hsub : N ⁻¹' B j ∩ splitShellNorm ⁻¹' I ⊆ B j := by
    intro x hx
    have hnorm : ‖N x‖ = ‖x‖ := by
      change ‖(x.1, (β / splitShellNorm x) • x.2)‖ = ‖x‖
      rw [Prod.norm_def, Prod.norm_def, norm_smul, hunit (splitShellNorm x) hx.2, one_mul]
    have h := hx.1
    change dist (N x) 0 ≤ (j : ℝ) at h
    change dist x 0 ≤ (j : ℝ)
    simpa only [dist_zero_right, hnorm] using h
  let C := Metric.closedBall (0 : Fin m → K) j
  let P := Measure.pi fun _ : Fin m => μ
  have hBC : B j ⊆ C ×ˢ C := by
    intro x hx
    change dist x 0 ≤ (j : ℝ) at hx
    simp only [dist_zero_right, Prod.norm_def, max_le_iff] at hx
    exact ⟨by simpa [C, dist_zero_right] using hx.1,
      by simpa [C, dist_zero_right] using hx.2⟩
  have hfinC : P C < ⊤ := (isCompact_closedBall (0 : Fin m → K) j).measure_lt_top
  have hfin : ambientHaar μ m (B j) < ⊤ := by
    apply (measure_mono hBC).trans_lt
    change (P.prod P) (C ×ˢ C) < ⊤
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top hfinC hfinC
  exact ENNReal.mul_lt_top hw.lt_top ((measure_mono hsub).trans_lt hfin)

omit [LocallyCompactSpace K] [ProperSpace K] in
private theorem splitUnitaryAction_mul {m : ℕ}
    (A B : (Matrix (Fin m) (Fin m) K)ˣ) (x : Point K m) :
    splitUnitaryAction (A * B) x = splitUnitaryAction A (splitUnitaryAction B x) := by
  apply Prod.ext
  · change (↑(A * B) : Matrix (Fin m) (Fin m) K) *ᵥ x.1 =
      (A : Matrix (Fin m) (Fin m) K) *ᵥ ((B : Matrix (Fin m) (Fin m) K) *ᵥ x.1)
    rw [Units.val_mul, mulVec_mulVec]
  · change (↑((A * B)⁻¹) : Matrix (Fin m) (Fin m) K)ᵀ *ᵥ x.2 =
      (↑A⁻¹ : Matrix (Fin m) (Fin m) K)ᵀ *ᵥ ((↑B⁻¹ : Matrix (Fin m) (Fin m) K)ᵀ *ᵥ x.2)
    rw [_root_.mul_inv_rev, Units.val_mul, transpose_mul, mulVec_mulVec]

/-- The split local orbit receives the prescribed chart measure. All
invariance and nullity come from the chart and the inverse orbit formula. -/
theorem exists_splitOrbitGauge [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    {n : ℕ} {G Y : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace Y]
    (μ : Measure K) [μ.IsAddHaarMeasure] [Regular μ] [SigmaFinite μ]
    (i j k : Fin (n + 2)) {β : K} (hβ : β ≠ 0) {H : Subgroup G}
    (O : OrbitSection H Y) (e : Y ≃ᵐ SplitShellFibre (ι := Fin (n + 2)) β)
    (φ : G →* (Matrix (Fin (n + 2)) (Fin (n + 2)) K)ˣ) (z : Point K (n + 2))
    (hOrbit : ∀ g, (e (O.orbit g)).val = splitUnitaryAction (φ g)⁻¹ z) :
    ∃ ν : Measure Y, Measure.map (Subtype.val ∘ e) ν = gaugeY μ i β ∧
      SigmaFinite ν ∧ ν {y | (e y).val.1 j = 0 ∨ (e y).val.2 k = 0} = 0 ∧
      ∀ g, MeasurePreserving (orbitRight O g) ν ν := by
  obtain ⟨I, c, hcompact, hopen, hmem, hpos, hfin, hc, hshell⟩ :=
    Liu.NonsplitTrace.exists_measurable_unit_scale μ β hβ
  have hI : MeasurableSet I := hopen.measurableSet
  have h0 : (0 : K) ∉ I := fun h => (hshell 0 h).1 rfl
  have hunit (s : K) (hs : s ∈ I) : ‖β / s‖ = 1 := by
    have hh := hshell s hs
    rw [← hh.2.2.1, mul_div_cancel_right₀ _ hh.1, norm_pow, hh.2.2.2, one_pow]
  have hratio (s : K) (hs : s ∈ I) :
      ∃ r : Kˣ, (r : K) = β / s ∧ distribHaarChar K r⁻¹ = 1 := by
    let r := Units.mk0 (β / s) (div_ne_zero hβ (hshell s hs).1)
    exact ⟨r, rfl, Liu.NonsplitUnitary.haarChar_eq_one_of_norm μ r (hunit s hs)⟩
  have hd : Measurable fun x : Fin (n + 2) → K => distribHaarChar K (liveCoefficient i x)⁻¹ :=
    measurable_inv_modulus μ (liveCoefficient i) (measurable_liveCoefficient_coe i)
  let base := e (O.orbit 1)
  let M := (ambientHaar μ (n + 2)).restrict (splitShellNorm ⁻¹' I)
  let N := splitShellNormalizeToFibre base
  let ν₀ := Measure.map N M
  let ν₁ := (μ I)⁻¹ • ν₀
  let ν : Measure Y := Measure.map e.symm ν₁
  have hmN : Measurable N := measurable_splitShellNormalizeToFibre base (measurableSet_singleton 0)
  have hE : Measure.map e ν = ν₁ := by
    unfold ν
    rw [Measure.map_map e.measurable e.symm.measurable]
    simp
  have hout : Measure.map Subtype.val ν₀ = Measure.map (splitShellNormalize β) M := by
    unfold ν₀
    rw [Measure.map_map measurable_subtype_coe hmN]
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem (measurable_splitShellNorm hI)] with x hx
    have hx0 : splitShellNorm x ≠ 0 := fun heq => h0 (heq ▸ hx)
    simp [N, splitShellNormalizeToFibre, hx0]
  have hAmbient : Measure.map (Subtype.val ∘ e) ν =
      (μ I)⁻¹ • Measure.map (splitShellNormalize β) M := by
    rw [← Measure.map_map measurable_subtype_coe e.measurable, hE]
    unfold ν₁
    rw [Measure.map_smul _ measurable_subtype_coe.aemeasurable, hout]
  have hp : Measure.map (Subtype.val ∘ e) ν = gaugeY μ i β :=
    hAmbient.trans (gaugeY_eq_normalizedAmbient μ i β I hI hpos hfin hratio hd).symm
  have hincl : Measurable (Subtype.val ∘ e) := measurable_subtype_coe.comp e.measurable
  refine ⟨ν, hp, ?_, ?_, ?_⟩
  · apply SigmaFinite.of_map ν hincl.aemeasurable
    rw [hAmbient]
    exact sigmaFinite_normalizedSplit μ β I hunit _ (ENNReal.inv_ne_top.mpr hpos)
  · let B : Set (Point K (n + 2)) := {x | x.1 j = 0 ∨ x.2 k = 0}
    have hB : MeasurableSet B := ((measurable_pi_apply j).comp measurable_fst
      (measurableSet_singleton 0)).union ((measurable_pi_apply k).comp measurable_snd
      (measurableSet_singleton 0))
    change ν ((Subtype.val ∘ e) ⁻¹' B) = 0
    rw [← Measure.map_apply hincl hB, hp]
    exact gaugeY_marked_pivot_null μ i j k β
  · intro g
    let R := splitShellFibreAction (β := β) (φ g)⁻¹
    have hR₀ : MeasurePreserving R ν₀ ν₀ := splitShellFibreMeasure_preserving μ base I hI h0 _
    have hR : MeasurePreserving R ν₁ ν₁ := by
      refine ⟨hR₀.measurable, ?_⟩
      unfold ν₁
      rw [Measure.map_smul _ hR₀.measurable.aemeasurable, hR₀.map_eq]
    have hright : orbitRight O g = e.symm ∘ R ∘ e := by
      funext y
      apply e.injective
      apply Subtype.ext
      change (e (O.orbit (O.lift y * g))).val = (e (e.symm (R (e y)))).val
      rw [e.apply_symm_apply]
      change (e (O.orbit (O.lift y * g))).val = splitUnitaryAction (φ g)⁻¹ (e y).val
      have hy : splitUnitaryAction (φ (O.lift y))⁻¹ z = (e y).val := by
        rw [← hOrbit, O.right_inverse]
      rw [hOrbit, map_mul, _root_.mul_inv_rev, splitUnitaryAction_mul, hy]
    rw [hright]
    exact (show MeasurePreserving e.symm ν₁ ν from ⟨e.symm.measurable, rfl⟩).comp
      (hR.comp ⟨e.measurable, hE⟩)

section Gram

variable {R : Type*} [CommRing R] [StarRing R] [MeasurableSpace R]
  {m : ℕ} (ξ : R ≃+* K × K)

/-- First split matrix factor, with inverse transport built in by Units.map. -/
def firstFactor : (Matrix (Fin m) (Fin m) R)ˣ →* (Matrix (Fin m) (Fin m) K)ˣ :=
  Units.map (((RingHom.fst K K).comp ξ.toRingHom).mapMatrix).toMonoidHom

/-- Second split matrix factor. -/
def secondFactor : (Matrix (Fin m) (Fin m) R)ˣ →* (Matrix (Fin m) (Fin m) K)ˣ :=
  Units.map (((RingHom.snd K K).comp ξ.toRingHom).mapMatrix).toMonoidHom

omit [LocallyCompactSpace K] [ProperSpace K] in
/-- The vector-covector chart uses the actual first Gram matrix to convert the
second vector coordinate to a covector. -/
def splitMarkedCoordinates (hξm : Measurable ξ) (hξi : Measurable ξ.symm)
    (J : (Matrix (Fin m) (Fin m) R)ˣ) : (Fin m → R) ≃ᵐ Point K m where
  toFun x := (fun i => (ξ (x i)).1, ((firstFactor ξ J : Matrix (Fin m) (Fin m) K)ᵀ) *ᵥ
    (fun i => (ξ (x i)).2))
  invFun p i := ξ.symm (p.1 i, (((↑(firstFactor ξ J)⁻¹ : Matrix (Fin m) (Fin m) K)ᵀ) *ᵥ p.2) i)
  left_inv x := by
    funext i
    apply ξ.injective
    rw [RingEquiv.apply_symm_apply]
    apply Prod.ext
    · rfl
    · let A := firstFactor ξ J
      change ((↑A⁻¹ : Matrix (Fin m) (Fin m) K)ᵀ *ᵥ
        ((↑A : Matrix (Fin m) (Fin m) K)ᵀ *ᵥ (fun j => (ξ (x j)).2))) i = _
      rw [mulVec_mulVec, ← transpose_mul, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, transpose_one, one_mulVec]
  right_inv p := by
    simp only [RingEquiv.apply_symm_apply]
    apply Prod.ext
    · rfl
    · let A := firstFactor ξ J
      change (↑A : Matrix (Fin m) (Fin m) K)ᵀ *ᵥ
        ((↑A⁻¹ : Matrix (Fin m) (Fin m) K)ᵀ *ᵥ p.2) = p.2
      rw [mulVec_mulVec, ← transpose_mul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, transpose_one, one_mulVec]
  measurable_toFun := by
    apply Measurable.prodMk
    · exact measurable_pi_iff.mpr fun j => (measurable_fst.comp hξm).comp (measurable_pi_apply j)
    · apply measurable_pi_iff.mpr
      intro j
      unfold mulVec dotProduct
      exact Finset.measurable_sum _ fun i _ =>
        ((measurable_snd.comp hξm).comp (measurable_pi_apply i)).const_mul _
  measurable_invFun := by
    apply measurable_pi_iff.mpr
    intro j
    refine hξi.comp <| ((measurable_pi_apply j).comp measurable_fst).prodMk ?_
    unfold mulVec dotProduct
    exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_snd).const_mul _

omit [LocallyCompactSpace K] [ProperSpace K] in
/-- The split norm is the first component of the original marked Hermitian
contraction in the vector basis. -/
theorem splitMarkedCoordinates_norm (hξm : Measurable ξ) (hξi : Measurable ξ.symm)
    (hstar : ∀ r, ξ (star r) = (ξ r).swap)
    (J : (Matrix (Fin m) (Fin m) R)ˣ) (x : Fin m → R) :
    splitShellNorm (splitMarkedCoordinates ξ hξm hξi J x) =
      (ξ ((fun j => star (x j)) ⬝ᵥ ((J : Matrix (Fin m) (Fin m) R) *ᵥ x))).1 := by
  let f : R →+* K := (RingHom.fst K K).comp ξ.toRingHom
  let M := (J : Matrix (Fin m) (Fin m) R)
  change (fun i => f (x i)) ⬝ᵥ (M.map f)ᵀ *ᵥ (fun i => (ξ (x i)).2) =
    f ((fun j => star (x j)) ⬝ᵥ (M *ᵥ x))
  rw [dotProduct_transpose_mulVec, RingHom.map_dotProduct]
  congr 1
  · funext j
    exact (congrArg Prod.fst (hstar (x j))).symm
  · funext j
    exact (RingHom.map_mulVec f M x j).symm

omit [LocallyCompactSpace K] [ProperSpace K] in
/-- A Hermitian Gram matrix has the same contraction in both split factors.
This identifies the fixed field norm and the vector–covector norm. -/
theorem splitMarkedCoordinates_norm_both (hξm : Measurable ξ) (hξi : Measurable ξ.symm)
    (hstar : ∀ r, ξ (star r) = (ξ r).swap)
    (J : (Matrix (Fin m) (Fin m) R)ˣ)
    (hJ : (J : Matrix (Fin m) (Fin m) R)ᴴ = ↑J) (x : Fin m → R) :
    ξ ((fun j => star (x j)) ⬝ᵥ ((J : Matrix (Fin m) (Fin m) R) *ᵥ x)) =
      let q := splitShellNorm (splitMarkedCoordinates ξ hξm hξi J x)
      (q,q) := by
  let f : R →+* K := (RingHom.fst K K).comp ξ.toRingHom
  let g : R →+* K := (RingHom.snd K K).comp ξ.toRingHom
  let M := (J : Matrix (Fin m) (Fin m) R)
  have hM : M.map g = (M.map f)ᵀ := by
    ext j k
    change (ξ (M j k)).2 = (ξ (M k j)).1
    have he : star (M j k) = M k j := congrArg (fun z : Matrix (Fin m) (Fin m) R => z k j) hJ
    rw [← he, hstar]
    rfl
  apply Prod.ext
  · exact (splitMarkedCoordinates_norm ξ hξm hξi hstar J x).symm
  · change g ((fun j => star (x j)) ⬝ᵥ (M *ᵥ x)) = (f ∘ x) ⬝ᵥ (M.map f)ᵀ *ᵥ (g ∘ x)
    rw [RingHom.map_dotProduct, show g ∘ (M *ᵥ x) = M.map g *ᵥ (g ∘ x)
      from funext (RingHom.map_mulVec g M x), hM]
    congr 1
    funext j
    exact congrArg Prod.snd (hstar (x j))

omit [LocallyCompactSpace K] [ProperSpace K] [StarRing R] in
/-- In a marked hyperbolic pair the opposite Gram column is the other field
component of the original pivot. -/
theorem splitMarkedCoordinates_copivot (hξm : Measurable ξ) (hξi : Measurable ξ.symm)
    (J : (Matrix (Fin m) (Fin m) R)ˣ) (j k : Fin m)
    (hj : ∀ l, (firstFactor ξ J : Matrix (Fin m) (Fin m) K) l k = if l = j then 1 else 0)
    (x : Fin m → R) :
    (splitMarkedCoordinates ξ hξm hξi J x).2 k = (ξ (x j)).2 := by
  change ∑ l, (firstFactor ξ J : Matrix (Fin m) (Fin m) K) l k * (ξ (x l)).2 = _
  simp [hj, ite_mul]
omit [LocallyCompactSpace K] [ProperSpace K] in
/-- The original split Gram equation gives precisely the inverse transpose
on the covector. This keeps the matrix action in the integral marked basis. -/
theorem splitMarkedCoordinates_action (hξm : Measurable ξ) (hξi : Measurable ξ.symm)
    (hstar : ∀ r, ξ (star r) = (ξ r).swap)
    (J A : (Matrix (Fin m) (Fin m) R)ˣ)
    (hA : (A : Matrix (Fin m) (Fin m) R)ᴴ * (J : Matrix (Fin m) (Fin m) R) *
      (A : Matrix (Fin m) (Fin m) R) = (J : Matrix (Fin m) (Fin m) R)) (x : Fin m → R) :
    splitMarkedCoordinates ξ hξm hξi J ((A : Matrix (Fin m) (Fin m) R) *ᵥ x) =
      splitUnitaryAction (firstFactor ξ A) (splitMarkedCoordinates ξ hξm hξi J x) := by
  let f : R →+* K := (RingHom.fst K K).comp ξ.toRingHom
  let g : R →+* K := (RingHom.snd K K).comp ξ.toRingHom
  let U := firstFactor ξ A
  let V := secondFactor ξ A
  let C := firstFactor ξ J
  have hT : f.mapMatrix (A : Matrix (Fin m) (Fin m) R)ᴴ = (V : Matrix (Fin m) (Fin m) K)ᵀ := by
    ext j k
    change (ξ (star ((A : Matrix (Fin m) (Fin m) R) k j))).1 = (ξ ((A : Matrix (Fin m) (Fin m) R) k j)).2
    exact congrArg Prod.fst (hstar _)
  have hG := congrArg f.mapMatrix hA
  rw [map_mul, map_mul, hT] at hG
  change (V : Matrix (Fin m) (Fin m) K)ᵀ * (C : Matrix (Fin m) (Fin m) K) *
    (U : Matrix (Fin m) (Fin m) K) = (C : Matrix (Fin m) (Fin m) K) at hG
  have hGt := congrArg Matrix.transpose hG
  simp only [transpose_mul, transpose_transpose] at hGt
  have hdual : (C : Matrix (Fin m) (Fin m) K)ᵀ * (V : Matrix (Fin m) (Fin m) K) =
      (↑U⁻¹ : Matrix (Fin m) (Fin m) K)ᵀ * (C : Matrix (Fin m) (Fin m) K)ᵀ := by
    have hi : (↑U⁻¹ : Matrix (Fin m) (Fin m) K)ᵀ * (U : Matrix (Fin m) (Fin m) K)ᵀ = 1 := by
      rw [← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one]
    calc
      _ = ((↑U⁻¹ : Matrix (Fin m) (Fin m) K)ᵀ * (U : Matrix (Fin m) (Fin m) K)ᵀ) *
          ((C : Matrix (Fin m) (Fin m) K)ᵀ * (V : Matrix (Fin m) (Fin m) K)) := by
        rw [hi, one_mul]
      _ = _ := by rw [mul_assoc, hGt]
  apply Prod.ext
  · funext j
    exact RingHom.map_mulVec f (A : Matrix (Fin m) (Fin m) R) x j
  · change (C : Matrix (Fin m) (Fin m) K)ᵀ *ᵥ (g ∘ ((A : Matrix (Fin m) (Fin m) R) *ᵥ x)) =
      (↑U⁻¹ : Matrix (Fin m) (Fin m) K)ᵀ *ᵥ ((C : Matrix (Fin m) (Fin m) K)ᵀ *ᵥ (g ∘ x))
    rw [show g ∘ ((A : Matrix (Fin m) (Fin m) R) *ᵥ x) = (V : Matrix (Fin m) (Fin m) K) *ᵥ (g ∘ x)
      from funext (RingHom.map_mulVec g (A : Matrix (Fin m) (Fin m) R) x),
      mulVec_mulVec, mulVec_mulVec, hdual]

def originalMarkedNorm (J : Matrix (Fin m) (Fin m) R) (x : Fin m → R) : R :=
  (star x) ⬝ᵥ (J *ᵥ x)

private def restrictBy {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (e : X ≃ᵐ Y)
    {p : X → Prop} {q : Y → Prop} (h : ∀ x, p x ↔ q (e x)) :
    {x // p x} ≃ᵐ {y // q y} where
  toEquiv := e.toEquiv.subtypeEquiv h
  measurable_toFun := (e.measurable.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := (e.symm.measurable.comp measurable_subtype_coe).subtype_mk

/-- Restrict the actual marked vector-basis equivalence to a nonzero
fixed-norm fibre. -/
def splitMarkedFibreCoordinates (hξm : Measurable ξ) (hξi : Measurable ξ.symm)
    (hstar : ∀ r, ξ (star r) = (ξ r).swap)
    (J : (Matrix (Fin m) (Fin m) R)ˣ) (β : K) :
    {x : Fin m → R // (ξ (originalMarkedNorm (J : Matrix (Fin m) (Fin m) R) x)).1 = β}
      ≃ᵐ SplitShellFibre (ι := Fin m) β := by
  apply restrictBy (splitMarkedCoordinates ξ hξm hξi J)
  intro x
  change (ξ (originalMarkedNorm (J : Matrix (Fin m) (Fin m) R) x)).1 = β ↔
    splitShellNorm (splitMarkedCoordinates ξ hξm hξi J x) = β
  rw [splitMarkedCoordinates_norm ξ hξm hξi hstar J x]
  rfl

/-- The full equality of the original Hermitian contraction with the fixed
field scalar identifies the very same split norm fibre. -/
def splitFullNormFibreCoordinates (hξm : Measurable ξ) (hξi : Measurable ξ.symm)
    (hstar : ∀ r, ξ (star r) = (ξ r).swap)
    (J : (Matrix (Fin m) (Fin m) R)ˣ)
    (hJ : (J : Matrix (Fin m) (Fin m) R)ᴴ = ↑J) (β : K) :
    {x : Fin m → R // originalMarkedNorm (J : Matrix (Fin m) (Fin m) R) x = ξ.symm (β,β)}
      ≃ᵐ SplitShellFibre (ι := Fin m) β := by
  apply restrictBy (splitMarkedCoordinates ξ hξm hξi J)
  intro x
  change originalMarkedNorm (J : Matrix (Fin m) (Fin m) R) x = ξ.symm (β,β) ↔
    splitShellNorm (splitMarkedCoordinates ξ hξm hξi J x) = β
  have h : ξ (originalMarkedNorm (J : Matrix (Fin m) (Fin m) R) x) =
      (splitShellNorm (splitMarkedCoordinates ξ hξm hξi J x),
        splitShellNorm (splitMarkedCoordinates ξ hξm hξi J x)) :=
    splitMarkedCoordinates_norm_both ξ hξm hξi hstar J hJ x
  constructor
  · intro hx
    rw [hx, RingEquiv.apply_symm_apply] at h
    exact (congrArg Prod.fst h).symm
  · intro hx
    apply ξ.injective
    rw [RingEquiv.apply_symm_apply, h, hx]
/-- Supply the split place witness starting in the original marked matrix
coordinates. The vector–covector action is computed here from Gram preservation. -/
theorem exists_splitMarkedOrbitGauge
    [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    {n : ℕ} {G : Type*} [Group G] [MeasurableSpace G]
    (hξm : Measurable ξ) (hξi : Measurable ξ.symm)
    (hstar : ∀ r, ξ (star r) = (ξ r).swap)
    (μ : Measure K) [μ.IsAddHaarMeasure] [Regular μ] [SigmaFinite μ]
    (J : (Matrix (Fin (n+2)) (Fin (n+2)) R)ˣ)
    (i j k : Fin (n+2)) {β : K} (hβ : β ≠ 0) {H : Subgroup G}
    (O : OrbitSection H
      {x : Fin (n+2) → R // (ξ (originalMarkedNorm (J : Matrix (Fin (n+2)) (Fin (n+2)) R) x)).1 = β})
    (ψ : G →* (Matrix (Fin (n+2)) (Fin (n+2)) R)ˣ)
    (hψ : ∀ g, (ψ g : Matrix (Fin (n+2)) (Fin (n+2)) R)ᴴ *
      (J : Matrix (Fin (n+2)) (Fin (n+2)) R) * (ψ g : Matrix (Fin (n+2)) (Fin (n+2)) R) =
      (J : Matrix (Fin (n+2)) (Fin (n+2)) R))
    (z : Fin (n+2) → R)
    (hOrbit : ∀ g, (O.orbit g).val = (↑(ψ g)⁻¹ : Matrix (Fin (n+2)) (Fin (n+2)) R) *ᵥ z) :
    let e := splitMarkedFibreCoordinates ξ hξm hξi hstar J β
    ∃ ν, Measure.map (Subtype.val ∘ e) ν = gaugeY μ i β ∧
      SigmaFinite ν ∧ ν {y | (e y).val.1 j = 0 ∨ (e y).val.2 k = 0} = 0 ∧
      ∀ g, MeasurePreserving (orbitRight O g) ν ν := by
  let e := splitMarkedFibreCoordinates ξ hξm hξi hstar J β
  let φ := (firstFactor ξ).comp ψ
  refine exists_splitOrbitGauge μ i j k hβ O e φ
    (splitMarkedCoordinates ξ hξm hξi J z) ?_
  intro g
  change splitMarkedCoordinates ξ hξm hξi J (O.orbit g).val =
    splitUnitaryAction (φ g)⁻¹ (splitMarkedCoordinates ξ hξm hξi J z)
  rw [hOrbit]
  have hs := splitMarkedCoordinates_action ξ hξm hξi hstar J (ψ g⁻¹) (hψ g⁻¹) z
  simpa only [φ, MonoidHom.comp_apply, map_inv] using hs
/-- Liu's numerical terminal value in the original split ring equals the
diagonal fixed-field terminal value. -/
def actualSplitNormCoordinates (hξm : Measurable ξ) (hξi : Measurable ξ.symm)
    (hstar : ∀ r, ξ (star r) = (ξ r).swap)
    (J : (Matrix (Fin m) (Fin m) R)ˣ)
    (hJ : (J : Matrix (Fin m) (Fin m) R)ᴴ = ↑J) (N : ℕ) :
    {x : Fin m → R // originalMarkedNorm (J : Matrix (Fin m) (Fin m) R) x = -(N : R)}
      ≃ᵐ SplitShellFibre (ι := Fin m) (-(N : K)) := by
  have hN : ξ.symm (-(N : K), -(N : K)) = -(N : R) := by
    change ξ.symm (-(N : K × K)) = -(N : R)
    rw [map_neg, map_natCast]
  let e : {x : Fin m → R // originalMarkedNorm (J : Matrix (Fin m) (Fin m) R) x = -(N : R)}
      ≃ᵐ {x : Fin m → R // originalMarkedNorm (J : Matrix (Fin m) (Fin m) R) x =
        ξ.symm (-(N : K), -(N : K))} :=
    { toFun := fun x => ⟨x.val, x.property.trans hN.symm⟩
      invFun := fun x => ⟨x.val, x.property.trans hN⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext rfl
      measurable_toFun := measurable_subtype_coe.subtype_mk
      measurable_invFun := measurable_subtype_coe.subtype_mk }
  exact e.trans (splitFullNormFibreCoordinates ξ hξm hξi hstar J hJ (-(N : K)))

/-- The split witness directly on Liu's numerical top fibre. The hypotheses
are the original split ring map, Gram, and inverse orbit formula. -/
theorem exists_actualSplitTopPlace
    [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    {n : ℕ} {G : Type*} [Group G] [MeasurableSpace G]
    (hξm : Measurable ξ) (hξi : Measurable ξ.symm)
    (hstar : ∀ r, ξ (star r) = (ξ r).swap)
    (μ : Measure K) [μ.IsAddHaarMeasure] [Regular μ] [SigmaFinite μ]
    (J : (Matrix (Fin (n+2)) (Fin (n+2)) R)ˣ)
    (hJ : (J : Matrix (Fin (n+2)) (Fin (n+2)) R)ᴴ = ↑J)
    (i j k : Fin (n+2)) (N : ℕ) (hN : N ≠ 0) {H : Subgroup G}
    (O : OrbitSection H
      {x : Fin (n+2) → R // originalMarkedNorm (J : Matrix (Fin (n+2)) (Fin (n+2)) R) x = -(N : R)})
    (ψ : G →* (Matrix (Fin (n+2)) (Fin (n+2)) R)ˣ)
    (hψ : ∀ g, (ψ g : Matrix (Fin (n+2)) (Fin (n+2)) R)ᴴ *
      (J : Matrix (Fin (n+2)) (Fin (n+2)) R) * (ψ g : Matrix (Fin (n+2)) (Fin (n+2)) R) =
      (J : Matrix (Fin (n+2)) (Fin (n+2)) R))
    (z : Fin (n+2) → R)
    (hOrbit : ∀ g, (O.orbit g).val = (↑(ψ g)⁻¹ : Matrix (Fin (n+2)) (Fin (n+2)) R) *ᵥ z) :
    let e := actualSplitNormCoordinates ξ hξm hξi hstar J hJ N
    ∃ ν, Measure.map (Subtype.val ∘ e) ν = gaugeY μ i (-(N : K)) ∧
      SigmaFinite ν ∧ ν {y | (e y).val.1 j = 0 ∨ (e y).val.2 k = 0} = 0 ∧
      ∀ g, MeasurePreserving (orbitRight O g) ν ν := by
  let e := actualSplitNormCoordinates ξ hξm hξi hstar J hJ N
  let φ := (firstFactor ξ).comp ψ
  have hβ : -(N : K) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hN)
  refine exists_splitOrbitGauge μ i j k hβ O e φ
    (splitMarkedCoordinates ξ hξm hξi J z) ?_
  intro g
  change splitMarkedCoordinates ξ hξm hξi J (O.orbit g).val =
    splitUnitaryAction (φ g)⁻¹ (splitMarkedCoordinates ξ hξm hξi J z)
  rw [hOrbit]
  have hs := splitMarkedCoordinates_action ξ hξm hξi hstar J (ψ g⁻¹) (hψ g⁻¹) z
  simpa only [φ, MonoidHom.comp_apply, map_inv] using hs
end Gram

#print axioms splitMarkedCoordinates_norm
#print axioms splitMarkedCoordinates_norm_both
#print axioms splitMarkedCoordinates_copivot
#print axioms splitMarkedCoordinates_action
#print axioms splitMarkedFibreCoordinates
#print axioms splitFullNormFibreCoordinates
#print axioms exists_splitMarkedOrbitGauge
#print axioms exists_actualSplitTopPlace
#print axioms measurable_inv_modulus
#print axioms sigmaFinite_normalizedSplit
#print axioms exists_splitOrbitGauge

end Liu.SplitTopPlace







