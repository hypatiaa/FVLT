import MarkedMatrixSections
import UnitPivotPlaces

/-! A local gauge and its Borel section descend to the original place-orbit
algebra along an entrywise star-compatible ring equivalence. -/

open Function Matrix MeasureTheory Set
open scoped Matrix

namespace Liu.Eq26TopFloor

open Liu.FloorHaar

variable {R L I : Type*} [CommRing R] [CommRing L] [StarRing R] [StarRing L]
  [Fintype I] [DecidableEq I]

section Algebra

variable (ξ : R ≃+* L) (hstar : ∀ x, ξ (star x) = star (ξ x))

omit [StarRing R] [StarRing L] [DecidableEq I] in
private theorem ringMap_mulVec (A : Matrix I I R) (x : I → R) :
    ξ ∘ (A *ᵥ x) = A.map ξ *ᵥ (ξ ∘ x) := by
  funext i
  exact RingHom.map_mulVec ξ.toRingHom A x i

include hstar in
omit [Fintype I] [DecidableEq I] in
private theorem ringMap_conjTranspose (A : Matrix I I R) :
    (Aᴴ).map ξ = (A.map ξ)ᴴ := by
  ext i j
  exact hstar (A j i)

private def matrixRingMap : Matrix I I R ≃+* Matrix I I L where
  __ := ξ.toEquiv.mapMatrix
  map_add' A B := Matrix.map_add ξ (map_add ξ) A B
  map_mul' A B := funext fun i => funext fun j => RingHom.map_matrix_mul A B i j ξ.toRingHom

private def matrixUnitsMap : (Matrix I I R)ˣ ≃* (Matrix I I L)ˣ :=
  Units.mapEquiv (matrixRingMap (I := I) ξ).toMulEquiv

include hstar in
private theorem matrixUnitsMap_mem_iff (J : Matrix I I R) (g : (Matrix I I R)ˣ) :
    matrixUnitsMap ξ g ∈ topGramGroup (J.map ξ) ↔ g ∈ topGramGroup J := by
  let f : Matrix I I R ≃+* Matrix I I L := matrixRingMap ξ
  change (f g.val)ᴴ * f J * f g.val = f J ↔ g.valᴴ * J * g.val = J
  have hf : f ((↑g : Matrix I I R)ᴴ) = (f ↑g)ᴴ := ringMap_conjTranspose ξ hstar _
  rw [← hf, ← map_mul, ← map_mul, f.injective.eq_iff]

/-- Entrywise transport of the literal marked unitary matrix groups. -/
def ringGramEquiv (J : Matrix I I R) : topGramGroup J ≃* topGramGroup (J.map ξ) where
  toFun g := ⟨matrixUnitsMap ξ g.val, (matrixUnitsMap_mem_iff ξ hstar J g.val).mpr g.property⟩
  invFun g := ⟨(matrixUnitsMap ξ).symm g.val,
    (matrixUnitsMap_mem_iff ξ hstar J _).mp (by simpa only [MulEquiv.apply_symm_apply] using g.property)⟩
  left_inv g := Subtype.ext ((matrixUnitsMap ξ).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((matrixUnitsMap ξ).apply_symm_apply g.val)
  map_mul' g k := Subtype.ext (map_mul (matrixUnitsMap ξ) g.val k.val)

include hstar in
omit [DecidableEq I] in
private theorem ringMap_norm (J : Matrix I I R) (x : I → R) :
    ξ (star x ⬝ᵥ (J *ᵥ x)) = star (ξ ∘ x) ⬝ᵥ ((J.map ξ) *ᵥ (ξ ∘ x)) := by
  calc
    _ = (ξ ∘ star x) ⬝ᵥ (ξ ∘ (J *ᵥ x)) := RingHom.map_dotProduct ξ.toRingHom _ _
    _ = _ := by
      have hl : (ξ ∘ star x) = star (ξ ∘ x) := funext fun i => hstar (x i)
      rw [hl, ringMap_mulVec ξ]

include hstar in
omit [DecidableEq I] in
private theorem ringMap_fibre_iff (J : Matrix I I R) (N : ℕ) (x : I → R) :
    ξ ∘ x ∈ topNormFibre (J.map ξ) N ↔ x ∈ topNormFibre J N := by
  change star (ξ ∘ x) ⬝ᵥ ((J.map ξ) *ᵥ (ξ ∘ x)) = -(N : L) ↔
    star x ⬝ᵥ (J *ᵥ x) = -(N : R)
  rw [← ringMap_norm ξ hstar, ← show ξ (-(N : R)) = -(N : L) by simp, ξ.injective.eq_iff]

end Algebra

variable [MeasurableSpace R] [MeasurableSpace L]

/-- The marked norm fibre, transported entrywise with its actual measurable
structure and without changing the target norm. -/
def ringFibreEquiv (ξ : R ≃+* L) (hstar : ∀ x, ξ (star x) = star (ξ x))
    (hm : Measurable ξ) (hmi : Measurable ξ.symm) (J : Matrix I I R) (N : ℕ) :
    topNormFibre J N ≃ᵐ topNormFibre (J.map ξ) N where
  toFun x := ⟨ξ ∘ x.val, (ringMap_fibre_iff ξ hstar J N x.val).mpr x.property⟩
  invFun y := ⟨ξ.symm ∘ y.val, (ringMap_fibre_iff ξ hstar J N _).mp (by
    have he : ξ ∘ (ξ.symm ∘ y.val) = y.val := funext fun i => ξ.apply_symm_apply (y.val i)
    rw [he]
    exact y.property)⟩
  left_inv x := Subtype.ext (funext fun i => ξ.symm_apply_apply (x.val i))
  right_inv y := Subtype.ext (funext fun i => ξ.apply_symm_apply (y.val i))
  measurable_toFun := (measurable_pi_iff.mpr fun i =>
    hm.comp ((measurable_pi_apply i).comp measurable_subtype_coe)).subtype_mk
  measurable_invFun := (measurable_pi_iff.mpr fun i =>
    hmi.comp ((measurable_pi_apply i).comp measurable_subtype_coe)).subtype_mk

theorem ringFibreEquiv_pivot (ξ : R ≃+* L) (hstar : ∀ x, ξ (star x) = star (ξ x))
    (hm : Measurable ξ) (hmi : Measurable ξ.symm) (J : Matrix I I R) (N : ℕ) (j : I) :
    ringFibreEquiv ξ hstar hm hmi J N ⁻¹' topPivotGood (J.map ξ) N j = topPivotGood J N j := by
  apply Set.ext
  intro x
  change IsUnit (ξ (x.val j)) ↔ IsUnit (x.val j)
  constructor
  · intro hx
    have h := hx.map ξ.symm.toMonoidHom
    change IsUnit (ξ.symm (ξ (x.val j))) at h
    simpa only [ξ.symm_apply_apply] using h
  · intro hx
    exact hx.map ξ.toMonoidHom

variable [TopologicalSpace R] [IsTopologicalRing R] [BorelSpace R]
  [TopologicalSpace L] [IsTopologicalRing L] [BorelSpace L]
  [MeasurableSpace (Matrix I I R)ˣ] [BorelSpace (Matrix I I R)ˣ]
  [MeasurableSpace (Matrix I I L)ˣ] [BorelSpace (Matrix I I L)ˣ]

omit [StarRing R] [StarRing L] [MeasurableSpace R] [MeasurableSpace L]
  [IsTopologicalRing R] [BorelSpace R] [IsTopologicalRing L] [BorelSpace L]
  [MeasurableSpace (Matrix I I R)ˣ] [BorelSpace (Matrix I I R)ˣ]
  [MeasurableSpace (Matrix I I L)ˣ] [BorelSpace (Matrix I I L)ˣ] in
private theorem continuous_matrixUnitsMap {ξ : R ≃+* L} (hc : Continuous ξ) :
    Continuous (matrixUnitsMap (I := I) ξ) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact Units.continuous_val.matrix_map hc
  · exact Units.continuous_coe_inv.matrix_map hc

omit [MeasurableSpace R] [MeasurableSpace L]
  [IsTopologicalRing R] [BorelSpace R] [IsTopologicalRing L] [BorelSpace L]
  [MeasurableSpace (Matrix I I R)ˣ] [BorelSpace (Matrix I I R)ˣ]
  [MeasurableSpace (Matrix I I L)ˣ] [BorelSpace (Matrix I I L)ˣ] in
private theorem continuous_ringGramEquiv_symm {ξ : R ≃+* L} (hci : Continuous ξ.symm)
    (hstar : ∀ x, ξ (star x) = star (ξ x)) (J : Matrix I I R) :
    Continuous ((ringGramEquiv ξ hstar J).symm) := by
  have hc : Continuous ((matrixUnitsMap (I := I) ξ).symm) := continuous_matrixUnitsMap hci
  exact (hc.comp continuous_subtype_val).subtype_mk _

variable (ξ : R ≃+* L) (hc : Continuous ξ) (hci : Continuous ξ.symm)
  (hstar : ∀ x, ξ (star x) = star (ξ x))
  (J : Matrix I I R) (N : ℕ) (z : I → R) (hz : z ∈ topNormFibre J N)

omit [IsTopologicalRing R] [IsTopologicalRing L]
  [MeasurableSpace (Matrix I I R)ˣ] [BorelSpace (Matrix I I R)ˣ]
  [BorelSpace (Matrix I I L)ˣ] in
private theorem ringSection_orbit (O : OrbitSection (topMarkedStabilizer (J.map ξ) (ξ ∘ z))
      (topNormFibre (J.map ξ) N))
    (hO : ∀ g, (O.orbit g).val = (↑g.val⁻¹ : Matrix I I L) *ᵥ (ξ ∘ z))
    (g : topGramGroup J) :
    ringFibreEquiv ξ hstar hc.measurable hci.measurable J N (localTopInverseOrbit J N z hz g) =
        O.orbit (ringGramEquiv ξ hstar J g) := by
  apply Subtype.ext
  rw [hO]
  exact ringMap_mulVec ξ _ z

include hz in
omit [IsTopologicalRing L] in
/-- Transfer the total section, prescribed fibre gauge, marked nullity, and
right invariance back to the original place-orbit algebra. -/
theorem ringLocalGauge (j : I) (O : OrbitSection (topMarkedStabilizer (J.map ξ) (ξ ∘ z))
      (topNormFibre (J.map ξ) N))
    (hO : ∀ g, (O.orbit g).val = (↑g.val⁻¹ : Matrix I I L) *ᵥ (ξ ∘ z))
    (ν : Measure (topNormFibre (J.map ξ) N)) [hσ : SigmaFinite ν]
    (hgood : MeasurableSet (topPivotGood (J.map ξ) N j))
    (hnull : ν (topPivotGood (J.map ξ) N j)ᶜ = 0)
    (hinv : ∀ g, MeasurePreserving (orbitRight O g) ν ν) :
    let e := ringFibreEquiv ξ hstar hc.measurable hci.measurable J N
    ∃ O₀ : OrbitSection (topMarkedStabilizer J z) (topNormFibre J N),
      (∀ g, (O₀.orbit g).val = (↑g.val⁻¹ : Matrix I I R) *ᵥ z) ∧
      MeasurableSet (topPivotGood J N j) ∧
      ∃ σ : Measure (topNormFibre J N), SigmaFinite σ ∧ Measure.map e σ = ν ∧
        σ (topPivotGood J N j)ᶜ = 0 ∧ ∀ g, MeasurePreserving (orbitRight O₀ g) σ σ := by
  dsimp only
  let e := ringFibreEquiv ξ hstar hc.measurable hci.measurable J N
  let G := ringGramEquiv ξ hstar J
  have hGm : Measurable G.symm := (continuous_ringGramEquiv_symm hci hstar J).measurable
  let s := G.symm ∘ O.lift ∘ e
  have hs : Measurable s := hGm.comp (O.lift_measurable.comp e.measurable)
  have ho (g : topGramGroup J) : e (localTopInverseOrbit J N z hz g) = O.orbit (G g) :=
    ringSection_orbit ξ hc hci hstar J N z hz O hO g
  have hsOrbit (x : topNormFibre J N) : (↑(s x).val⁻¹ : Matrix I I R) *ᵥ z = x.val := by
    have hh := ho (s x)
    change _ = O.orbit (G (G.symm (O.lift (e x)))) at hh
    rw [G.apply_symm_apply, O.right_inverse] at hh
    exact congrArg Subtype.val (e.injective hh)
  let O₀ := localTopOrbitSection J N z hz s hs hsOrbit
  have hOp (g : topGramGroup J) :
      e ∘ orbitRight O₀ g = orbitRight O (G g) ∘ e := by
    funext x
    change e (localTopInverseOrbit J N z hz (s x * g)) = O.orbit (O.lift (e x) * G g)
    rw [ho, map_mul]
    change O.orbit (G (G.symm (O.lift (e x))) * G g) = _
    rw [G.apply_symm_apply]
  let σ := Measure.map e.symm ν
  have hσ : SigmaFinite σ := e.symm.sigmaFinite_map
  have he : MeasurePreserving e σ ν := by
    refine ⟨e.measurable, ?_⟩
    rw [Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]
  have hpre : e ⁻¹' topPivotGood (J.map ξ) N j = topPivotGood J N j :=
    ringFibreEquiv_pivot ξ hstar hc.measurable hci.measurable J N j
  have hg : MeasurableSet (topPivotGood J N j) := hpre ▸ e.measurable hgood
  refine ⟨O₀, fun _ => rfl, hg, σ, hσ, he.map_eq, ?_, ?_⟩
  · rw [← hpre, ← Set.preimage_compl]
    exact ((Measure.map_apply e.measurable hgood.compl).symm.trans
      (congrArg (fun μ : Measure (topNormFibre (J.map ξ) N) => μ (topPivotGood (J.map ξ) N j)ᶜ)
        he.map_eq)).trans hnull
  · intro g
    have h₀ : MeasurePreserving (e ∘ orbitRight O₀ g) σ ν := by
      rw [hOp]
      exact (hinv (G g)).comp he
    have h₁ := he.symm.comp h₀
    have hh : e.symm ∘ (e ∘ orbitRight O₀ g) = orbitRight O₀ g :=
      funext fun x => e.symm_apply_apply (orbitRight O₀ g x)
    rwa [hh] at h₁

#print axioms ringGramEquiv
#print axioms ringFibreEquiv
#print axioms ringLocalGauge

end Liu.Eq26TopFloor
