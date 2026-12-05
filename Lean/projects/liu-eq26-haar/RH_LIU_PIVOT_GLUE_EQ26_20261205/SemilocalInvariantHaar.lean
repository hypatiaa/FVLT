import OrbitFloorHaar
import GluedLocalFactors
import SplitUnitaryHaar

/-! Assemble a semilocal orbit measure from the local invariant measures and
transport it through the measurable coordinates of the exact orbit. -/

open MeasureTheory MeasureTheory.Measure Set

namespace Liu.FloorHaar

/-- A norm fibre of an original semilocal space is the product of the local
norm fibres when its norm is coordinatewise in the ambient measurable chart. -/
def semilocalNormFibreCoordinates {ι A : Type*} {X D : ι → Type*}
    [MeasurableSpace A] [∀ i, MeasurableSpace (X i)]
    (N : A → ∀ i, D i) (q : ∀ i, X i → D i) (t : ∀ i, D i)
    (e : A ≃ᵐ ∀ i, X i) (hq : ∀ a i, N a i = q i (e a i)) :
    {a : A // N a = t} ≃ᵐ ∀ i, {x : X i // q i x = t i} where
  toFun a i := ⟨e a.val i, (hq a.val i).symm.trans (congrFun a.property i)⟩
  invFun x := ⟨e.symm (fun i => (x i).val), funext fun i => by
    rw [hq, e.apply_symm_apply]
    exact (x i).property⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.val)
  right_inv x := funext fun i => Subtype.ext
    (congrFun (e.apply_symm_apply fun i => (x i).val) i)
  measurable_toFun := measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).comp (e.measurable.comp measurable_subtype_coe)).subtype_mk
  measurable_invFun := (e.symm.measurable.comp (measurable_pi_iff.mpr fun i =>
    measurable_subtype_coe.comp (measurable_pi_apply i))).subtype_mk

section GluedCoordinates

open LiuGluedFactors

variable {ι V : Type*} {K : V → Type*} [∀ v, CommRing (K v)] [∀ v, StarRing (K v)]
  [∀ v, MeasurableSpace (K v)] [∀ v, MeasurableMul₂ (K v)]
  [∀ v, MeasurableAdd₂ (K v)] [∀ v, MeasurableSub₂ (K v)]

/-- The previously established glued-basis chart and its inverse are measurable
in the product measurable spaces of the original coordinates. -/
def measurableGluedProductChart (π : ∀ v, (K v)ˣ) :
    Coordinates ι (∀ v, K v) ≃ᵐ ∀ v, Coordinates ι (K v) where
  toEquiv := productChart π
  measurable_toFun := measurable_pi_iff.mpr fun v => by
    change Measurable fun x : Coordinates ι (∀ v, K v) =>
      ((fun i => x.1 i v), star (π v : K v) * x.2.1 v,
        x.2.2 v - (↑(π v)⁻¹ : K v) * x.2.1 v)
    fun_prop
  measurable_invFun := by
    change Measurable fun x : (∀ v, Coordinates ι (K v)) =>
      ((fun i v => (x v).1 i), (fun v => star (↑(π v)⁻¹ : K v) * (x v).2.1),
        fun v => invScale (π v) * (x v).2.1 + (x v).2.2)
    fun_prop

/-- The marked fibre of the rational norm over the semilocal ring identifies
measurably with the glued Gram fibre in each conjugation orbit. -/
def measurableGluedNormFibre (π : ∀ v, (K v)ˣ)
    (other : ∀ v, (ι → K v) → (ι → K v) → K v) (t : ∀ v, K v) :
    {x : Coordinates ι (∀ v, K v) //
      (fun v => rationalPairing (other v) (π v) (productCoordinates x v)
        (productCoordinates x v)) = t} ≃ᵐ
      ∀ v, {x : Coordinates ι (K v) // gluedPairing (other v) (π v) x x = t v} :=
  semilocalNormFibreCoordinates
    (fun x v => rationalPairing (other v) (π v) (productCoordinates x v) (productCoordinates x v))
    (fun v x => gluedPairing (other v) (π v) x x) t (measurableGluedProductChart π)
    (fun x v => congrFun (productChart_preserves_pairing π other x x) v)

end GluedCoordinates

section NormShell

variable {A D Y : Type*} [MeasurableSpace A] [MeasurableSpace D] [MeasurableSpace Y]

/-- Restrict invariant ambient Haar to a norm shell and push it forward by a
measurable normalization. Equivariance is only needed on the chosen shell. -/
theorem map_norm_shell_preserving (μ : Measure A) {f : A → A} {r : Y → Y}
    {q : A → D} {normalize : A → Y} {shell : Set D}
    (hf : MeasurePreserving f μ μ) (hq : Measurable q) (hshell : MeasurableSet shell)
    (hfixed : ∀ a, q (f a) = q a) (hn : Measurable normalize) (hr : Measurable r)
    (hcomm : ∀ a, q a ∈ shell → r (normalize a) = normalize (f a)) :
    MeasurePreserving r (Measure.map normalize (μ.restrict (q ⁻¹' shell)))
      (Measure.map normalize (μ.restrict (q ⁻¹' shell))) := by
  have hpre : f ⁻¹' (q ⁻¹' shell) = q ⁻¹' shell := by
    ext a
    change q (f a) ∈ shell ↔ q a ∈ shell
    rw [hfixed]
  have hrestricted := hf.restrict_preimage (hq hshell)
  rw [hpre] at hrestricted
  have hcomm' : r ∘ normalize =ᵐ[μ.restrict (q ⁻¹' shell)] normalize ∘ f :=
    (ae_restrict_mem (hq hshell)).mono fun a ha => hcomm a ha
  refine ⟨hr, ?_⟩
  rw [Measure.map_map hr hn, Measure.map_congr hcomm',
    ← Measure.map_map hn hf.measurable, hrestricted.map_eq]

end NormShell

section SplitNormShell

open Matrix

variable {ι K : Type*} [Fintype ι] [NontriviallyNormedField K]
  [MeasurableSpace K]

/-- The split Hermitian norm in vector–covector coordinates. -/
def splitShellNorm (z : (ι → K) × (ι → K)) : K := z.1 ⬝ᵥ z.2

/-- Move the norm to `β` by rescaling the covector with `β / Q(z)`. -/
def splitShellNormalize (β : K) (z : (ι → K) × (ι → K)) : (ι → K) × (ι → K) :=
  (z.1, (β / splitShellNorm z) • z.2)

omit [MeasurableSpace K] in
theorem splitShellNorm_normalize (β : K) (z : (ι → K) × (ι → K))
    (hz : splitShellNorm z ≠ 0) : splitShellNorm (splitShellNormalize β z) = β := by
  change z.1 ⬝ᵥ ((β / splitShellNorm z) • z.2) = β
  rw [dotProduct_smul, smul_eq_mul]
  exact div_mul_cancel₀ β hz

variable [MeasurableAdd₂ K] [MeasurableMul₂ K]

theorem measurable_splitShellNorm : Measurable (splitShellNorm (ι := ι) (K := K)) := by
  unfold splitShellNorm dotProduct
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd)

variable [MeasurableDiv₂ K]

theorem measurable_splitShellNormalize (β : K) :
    Measurable (splitShellNormalize (ι := ι) β) := by
  refine measurable_fst.prodMk (measurable_pi_iff.mpr fun i => ?_)
  change Measurable (fun z : (ι → K) × (ι → K) => (β / splitShellNorm z) * z.2 i)
  exact (measurable_const.div measurable_splitShellNorm).mul
    ((measurable_pi_apply i).comp measurable_snd)

variable [DecidableEq ι] [BorelSpace K]

omit [MeasurableDiv₂ K] [MeasurableMul₂ K] in
theorem splitShellNormalize_commutes (β : K) (A : (Matrix ι ι K)ˣ)
    (z : (ι → K) × (ι → K)) :
    splitUnitaryAction A (splitShellNormalize β z) =
      splitShellNormalize β (splitUnitaryAction A z) := by
  apply Prod.ext
  · rfl
  · change (↑A⁻¹ : Matrix ι ι K)ᵀ *ᵥ ((β / splitShellNorm z) • z.2) =
      (β / splitShellNorm (splitUnitaryAction A z)) • ((↑A⁻¹ : Matrix ι ι K)ᵀ *ᵥ z.2)
    rw [show splitShellNorm (splitUnitaryAction A z) = splitShellNorm z from
      splitUnitaryAction_preserves_norm A z, mulVec_smul]

/-- For any measurable norm shell, the normalized pushforward of the shell's
original additive Haar is invariant under the actual split unitary action. -/
theorem splitShellMeasure_preserving [LocallyCompactSpace K] (μ : Measure K)
    [μ.IsAddHaarMeasure] [Regular μ] [SigmaFinite μ] (β : K)
    (shell : Set K) (hshell : MeasurableSet shell) (A : (Matrix ι ι K)ˣ) :
    let ν := Measure.pi fun _ : ι => μ
    let νβ := Measure.map (splitShellNormalize β)
      ((ν.prod ν).restrict (splitShellNorm ⁻¹' shell))
    MeasurePreserving (splitUnitaryAction A) νβ νβ :=
  map_norm_shell_preserving _ (splitUnitaryAction_preserves_haar μ A)
    measurable_splitShellNorm hshell (splitUnitaryAction_preserves_norm A)
    (measurable_splitShellNormalize β) (splitUnitaryAction A).measurable
    (fun z _ => splitShellNormalize_commutes β A z)

/-- The measurable norm fibre in split vector–covector coordinates. -/
abbrev SplitShellFibre (β : K) := {z : (ι → K) × (ι → K) // splitShellNorm z = β}

/-- The shell normalization as a map to the fibre. The chosen value on the zero
norm locus is irrelevant for measures supported on a nonzero shell. -/
noncomputable def splitShellNormalizeToFibre {β : K} (base : SplitShellFibre (ι := ι) β)
    (z : (ι → K) × (ι → K)) : SplitShellFibre (ι := ι) β := by
  classical
  exact if hz : splitShellNorm z = 0 then base
    else ⟨splitShellNormalize β z, splitShellNorm_normalize β z hz⟩

omit [DecidableEq ι] [BorelSpace K] in
theorem measurable_splitShellNormalizeToFibre {β : K} (base : SplitShellFibre (ι := ι) β)
    (hzero : MeasurableSet ({0} : Set K)) : Measurable (splitShellNormalizeToFibre base) := by
  classical
  let zeroSet : Set ((ι → K) × (ι → K)) := {z | splitShellNorm z = 0}
  have hset : MeasurableSet zeroSet := by
    simpa only [zeroSet, Set.preimage, Set.mem_singleton_iff] using
      (measurable_splitShellNorm (ι := ι) hzero)
  unfold splitShellNormalizeToFibre
  refine Measurable.dite (s := zeroSet) (f := fun _ => base)
    (g := fun z => ⟨splitShellNormalize β z.val, splitShellNorm_normalize β z.val z.property⟩)
    measurable_const ?_ hset
  exact ((measurable_splitShellNormalize (ι := ι) β).comp measurable_subtype_coe).subtype_mk

/-- The actual split action restricted to the norm fibre. -/
def splitShellFibreAction {β : K} (A : (Matrix ι ι K)ˣ) (z : SplitShellFibre (ι := ι) β) :
    SplitShellFibre (ι := ι) β :=
  ⟨splitUnitaryAction A z.val, (splitUnitaryAction_preserves_norm A z.val).trans z.property⟩

/-- A nonzero shell gives an invariant measure on the fibre itself, with the
split action restricted from its ambient Haar-preserving realization. -/
theorem splitShellFibreMeasure_preserving [LocallyCompactSpace K] (μ : Measure K)
    [μ.IsAddHaarMeasure] [Regular μ] [SigmaFinite μ] {β : K}
    (base : SplitShellFibre (ι := ι) β) (shell : Set K) (hshell : MeasurableSet shell)
    (h0 : (0 : K) ∉ shell) (A : (Matrix ι ι K)ˣ) :
    let ν := Measure.pi fun _ : ι => μ
    let νβ := Measure.map (splitShellNormalizeToFibre base)
      ((ν.prod ν).restrict (splitShellNorm ⁻¹' shell))
    MeasurePreserving (splitShellFibreAction A) νβ νβ := by
  refine map_norm_shell_preserving _ (splitUnitaryAction_preserves_haar μ A)
    measurable_splitShellNorm hshell (splitUnitaryAction_preserves_norm A)
    (measurable_splitShellNormalizeToFibre base (measurableSet_singleton 0))
    ((splitUnitaryAction A).measurable.comp measurable_subtype_coe).subtype_mk ?_
  intro z hz
  have hq : splitShellNorm z ≠ 0 := fun heq => h0 (heq ▸ hz)
  have hqA : splitShellNorm (splitUnitaryAction A z) ≠ 0 :=
    show (splitUnitaryAction A z).1 ⬝ᵥ (splitUnitaryAction A z).2 ≠ 0 from
      (splitUnitaryAction_preserves_norm A z).symm ▸ hq
  apply Subtype.ext
  simpa [splitShellFibreAction, splitShellNormalizeToFibre, hq, hqA] using
    splitShellNormalize_commutes β A z

end SplitNormShell

section Product

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]

/-- A point fails a local chart condition in at least one factor on a null set
of the product measure. The local exceptional sets need not be measurable. -/
theorem semilocal_exceptional_union_null (bad : ∀ i, Set (X i))
    (hbad : ∀ i, μ i (bad i) = 0) :
    Measure.pi μ (⋃ i, Function.eval i ⁻¹' bad i) = 0 :=
  measure_iUnion_null_iff.mpr fun i => Measure.pi_eval_preimage_null μ (hbad i)

/-- The product of conull local domains is conull for the product measure. -/
theorem semilocal_chart_conull (good : ∀ i, Set (X i))
    (hgood : ∀ i, μ i (good i)ᶜ = 0) :
    Measure.pi μ (Set.univ.pi good)ᶜ = 0 := by
  rw [show (Set.univ.pi good)ᶜ = ⋃ i, Function.eval i ⁻¹' (good i)ᶜ by
    ext x
    simp [Set.mem_pi, Function.eval]]
  exact semilocal_exceptional_union_null μ (fun i => (good i)ᶜ) hgood

/-- The measure on the semilocal orbit in its original coordinates. -/
noncomputable def semilocalOrbitMeasure {Y : Type*} [MeasurableSpace Y]
    (e : Y ≃ᵐ ∀ i, X i) : Measure Y :=
  Measure.map e.symm (Measure.pi μ)

omit [∀ i, SigmaFinite (μ i)] in
/-- Reading the local coordinates of the assembled measure recovers the
literal product, with its local normalizations. -/
theorem map_semilocalOrbitMeasure {Y : Type*} [MeasurableSpace Y]
    (e : Y ≃ᵐ ∀ i, X i) :
    Measure.map e (semilocalOrbitMeasure μ e) = Measure.pi μ := by
  unfold semilocalOrbitMeasure
  rw [Measure.map_map e.measurable e.symm.measurable,
    show (e ∘ e.symm) = id from funext e.apply_symm_apply, Measure.map_id]

/-- Conull product charts pull back to conull domains on the semilocal orbit. -/
theorem semilocalOrbitMeasure_chart_conull {Y : Type*} [MeasurableSpace Y]
    (e : Y ≃ᵐ ∀ i, X i) (good : ∀ i, Set (X i))
    (hgood : ∀ i, μ i (good i)ᶜ = 0) :
    semilocalOrbitMeasure μ e (e ⁻¹' Set.univ.pi good)ᶜ = 0 := by
  rw [semilocalOrbitMeasure, e.symm.map_apply, ← Set.preimage_compl]
  rw [show e.symm ⁻¹' (e ⁻¹' (Set.univ.pi good)ᶜ) = (Set.univ.pi good)ᶜ by
    ext x
    simp]
  exact semilocal_chart_conull μ good hgood

end Product

section OrbitCoordinate

variable {G Y : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace Y]
  {H : Subgroup G} (O : OrbitSection H Y)

/-- Right translation on the orbit of a group element agrees with right
translation on the element itself, for any choice of the orbit lift. -/
theorem orbitRight_orbit (g k : G) : orbitRight O g (O.orbit k) = O.orbit (k * g) := by
  change O.orbit (O.lift (O.orbit k) * g) = O.orbit (k * g)
  apply (O.same_fibre _ _).2
  have heq : O.lift (O.orbit k) * g * (k * g)⁻¹ = O.lift (O.orbit k) * k⁻¹ := by
    group
  rw [heq]
  exact (O.same_fibre _ _).1 (O.right_inverse (O.orbit k))

end OrbitCoordinate

section Semilocal

variable {ι G Y : Type*} [Fintype ι] {K X : ι → Type*}
  [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSpace Y]
  [∀ i, Group (K i)] [∀ i, MeasurableSpace (K i)] [∀ i, MeasurableSpace (X i)]
  {H : Subgroup G} {J : ∀ i, Subgroup (K i)}
  (O : OrbitSection H Y) (L : ∀ i, OrbitSection (J i) (X i))
  (e : Y ≃ᵐ ∀ i, X i) (φ : G →* ∀ i, K i)
  (hq : ∀ g i, e (O.orbit g) i = (L i).orbit (φ g i))

include hq

omit [Fintype ι] [MeasurableMul₂ G] [MeasurableInv G] in
/-- Compatibility of the orbit maps alone gives compatibility of the actions.
The global and local lifts may be chosen independently. -/
theorem semilocal_orbitRight_apply (g : G) (y : Y) (i : ι) :
    e (orbitRight O g y) i = orbitRight (L i) (φ g i) (e y i) := by
  have hy : e y i = (L i).orbit (φ (O.lift y) i) := by
    simpa only [O.right_inverse] using hq (O.lift y) i
  change e (O.orbit (O.lift y * g)) i = _
  rw [hq, map_mul]
  change (L i).orbit (φ (O.lift y) i * φ g i) = _
  rw [hy, orbitRight_orbit]

variable (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
  (hμ : ∀ i k, MeasurePreserving (orbitRight (L i) k) (μ i) (μ i))

include hμ

omit [MeasurableInv G] in
/-- Construct the invariance input of `floorMeasure_right_invariant` from the
measure-preserving right actions of the local factors. -/
theorem semilocalOrbitMeasure_right_preserving (g : G) :
    MeasurePreserving (orbitRight O g) (semilocalOrbitMeasure μ e) (semilocalOrbitMeasure μ e) := by
  let r : (∀ i, X i) → ∀ i, X i := fun x i => orbitRight (L i) (φ g i) (x i)
  have hp : MeasurePreserving r (Measure.pi μ) (Measure.pi μ) :=
    measurePreserving_pi μ μ (fun i => hμ i (φ g i))
  have hr : Measurable (orbitRight O g) :=
    O.orbit_measurable.comp (O.lift_measurable.mul_const g)
  have hcomp : orbitRight O g ∘ e.symm = e.symm ∘ r := by
    funext x
    apply e.injective
    funext i
    simpa [r] using semilocal_orbitRight_apply O L e φ hq g (e.symm x) i
  refine ⟨hr, ?_⟩
  unfold semilocalOrbitMeasure
  rw [Measure.map_map hr e.symm.measurable, hcomp,
    ← Measure.map_map e.symm.measurable hp.measurable, hp.map_eq]

/-- The floor measure built from the local orbit measures and the chosen
right Haar on the stabilizer is right invariant. -/
theorem floorMeasure_semilocal_right_invariant (ρ : Measure H)
    [ρ.IsMulRightInvariant] [SFinite ρ] :
    (floorMeasure O ρ (semilocalOrbitMeasure μ e)).IsMulRightInvariant := by
  let : SigmaFinite (semilocalOrbitMeasure μ e) := e.symm.sigmaFinite_map
  exact floorMeasure_right_invariant O ρ (semilocalOrbitMeasure μ e)
    (semilocalOrbitMeasure_right_preserving O L e φ hq μ hμ)

end Semilocal

#print axioms semilocalNormFibreCoordinates
#print axioms measurableGluedNormFibre
#print axioms map_norm_shell_preserving
#print axioms splitShellNorm_normalize
#print axioms splitShellNormalize_commutes
#print axioms splitShellMeasure_preserving
#print axioms splitShellFibreMeasure_preserving
#print axioms semilocal_exceptional_union_null
#print axioms semilocalOrbitMeasure_chart_conull
#print axioms map_semilocalOrbitMeasure
#print axioms semilocal_orbitRight_apply
#print axioms semilocalOrbitMeasure_right_preserving
#print axioms floorMeasure_semilocal_right_invariant

end Liu.FloorHaar
