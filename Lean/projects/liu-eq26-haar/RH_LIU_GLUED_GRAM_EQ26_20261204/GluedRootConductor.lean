import SemilocalUnitaryFactors
import MarkedMixedGramLevel

/-! Principal level on the *glued* lattice makes the simple-root character trivial on `U ∩ J`.
The isotropic vectors and `z` are unchanged by the marked basis change. -/

open Set LiuOrbitalSupport
open scoped BigOperators

namespace LiuGluedFactors

variable {ι K : Type*} {n : ℕ} [DecidableEq ι] [CommRing K] [StarRing K]

def unchangedBasis (i : ι) : Coordinates ι K := (fun j => if j = i then 1 else 0, 0, 0)

def lastMarked : Coordinates ι K := (0, 0, 1)

omit [StarRing K] in
private theorem integral_unchangedBasis (O : Subring K) (i : ι) :
    integralCoordinates O (unchangedBasis i) := by
  refine ⟨fun j => ?_, O.zero_mem, O.zero_mem⟩
  by_cases hi : j = i <;> simp [unchangedBasis, hi]

omit [DecidableEq ι] [StarRing K] in
private theorem integral_lastMarked (O : Subring K) :
    integralCoordinates O (lastMarked : Coordinates ι K) :=
  ⟨fun _ => O.zero_mem, O.zero_mem, O.one_mem⟩

@[simp] theorem gluedChart_unchangedBasis (π : Kˣ) (i : ι) :
    gluedChart π (unchangedBasis i) = (unchangedBasis i : Coordinates ι K) := by
  simp [unchangedBasis]

omit [DecidableEq ι] in
@[simp] theorem gluedChart_lastMarked (π : Kˣ) :
    gluedChart π lastMarked = (lastMarked : Coordinates ι K) := by
  simp [lastMarked]

/-- The relevant consequence of principal congruence in the glued basis. A difference in the
coefficient lattice reduced modulo `d` has each unchanged coefficient in `d`. -/
def firstCoordinatesPrincipal (O : Subring K) (π : Kˣ) (d : Ideal O)
    (u : Coordinates ι K → Coordinates ι K) : Prop :=
  ∀ a, integralCoordinates O a → ∀ i,
    ((gluedChart π).symm (u (gluedChart π a))).1 i - a.1 i ∈ idealImage O d

def gluedSimpleRootSum (mark : Fin (n+1) → ι) (u : Coordinates ι K → Coordinates ι K) : K :=
  (∑ j : Fin n, (u (unchangedBasis (mark j.succ))).1 (mark j.castSucc)) +
    (u lastMarked).1 (mark (Fin.last n))

private def idealImageAddSubgroup (O : Subring K) (d : Ideal O) : AddSubgroup K :=
  d.toAddSubgroup.map O.subtype.toAddMonoidHom

theorem gluedSimpleRootSum_principal (O : Subring K) (π : Kˣ) (d : Ideal O)
    (mark : Fin (n+1) → ι) (hinj : Function.Injective mark)
    (u : Coordinates ι K → Coordinates ι K) (hu : firstCoordinatesPrincipal O π d u) :
    gluedSimpleRootSum mark u ∈ idealImage O d := by
  have hentry (j : Fin n) : (u (unchangedBasis (mark j.succ))).1 (mark j.castSucc) ∈ idealImage O d := by
    have hij : mark j.castSucc ≠ mark j.succ := fun eq => by
      have hv := congrArg Fin.val (hinj eq)
      exact Nat.ne_of_lt (Nat.lt_succ_self j.val) hv
    have hd := hu (unchangedBasis (mark j.succ)) (integral_unchangedBasis O _) (mark j.castSucc)
    rw [gluedChart_unchangedBasis] at hd
    have hzero : (unchangedBasis (mark j.succ) : Coordinates ι K).1 (mark j.castSucc) = 0 := by
      simp only [unchangedBasis, ite_eq_right hij]
    simpa only [gluedChart_symm_apply, hzero, sub_zero] using hd
  have hlast : (u lastMarked).1 (mark (Fin.last n)) ∈ idealImage O d := by
    have hd := hu lastMarked (integral_lastMarked O) (mark (Fin.last n))
    rw [gluedChart_lastMarked] at hd
    simpa only [gluedChart_symm_apply, show (lastMarked : Coordinates ι K).1 (mark (Fin.last n)) = 0 from rfl,
      sub_zero] using hd
  change gluedSimpleRootSum mark u ∈ idealImageAddSubgroup O d
  apply (idealImageAddSubgroup O d).add_mem
  · exact (idealImageAddSubgroup O d).sum_mem (fun i _ => hentry i)
  · exact hlast

/-- The conductor input is just the specified finite additive character's triviality on the
scaled integral ideal. The simple-root divisibility is proved in the glued chart. -/
theorem gluedPrincipal_character_trivial (O : Subring K) (π : Kˣ) (d : Ideal O)
    (mark : Fin (n+1) → ι) (hinj : Function.Injective mark)
    (u : Coordinates ι K → Coordinates ι K) (hu : firstCoordinatesPrincipal O π d u)
    (additive : K → ℂ) (den : Kˣ)
    (hconductor : ∀ x ∈ idealImage O d, markedRootPhase additive den x = 1) :
    markedRootPhase additive den (gluedSimpleRootSum mark u) = 1 :=
  hconductor _ (gluedSimpleRootSum_principal O π d mark hinj u hu)

def gluedCoordinateVector : Coordinates ι K ≃ (ι ⊕ Bool → K) where
  toFun a := Sum.elim a.1 (fun b => if b then a.2.2 else a.2.1)
  invFun a := (fun i => a (.inl i), a (.inr false), a (.inr true))
  left_inv a := rfl
  right_inv a := by
    funext i
    rcases i with i | b
    · rfl
    · cases b <;> rfl

open scoped Matrix in
/-- A matrix in the glued basis acts on rational coordinates by the verified basis chart. -/
def gluedMatrixAction [Fintype ι] (π : Kˣ) (M : Matrix (ι ⊕ Bool) (ι ⊕ Bool) K) (a : Coordinates ι K) :
    Coordinates ι K :=
  gluedChart π (gluedCoordinateVector.symm (M *ᵥ gluedCoordinateVector ((gluedChart π).symm a)))

omit [StarRing K] in
private theorem idealImage_mul_right (O : Subring K) (d : Ideal O) {a b : K}
    (ha : a ∈ idealImage O d) (hb : b ∈ O) : a*b ∈ idealImage O d := by
  obtain ⟨u, hu, rfl⟩ := ha
  refine ⟨u * ⟨b,hb⟩, ?_, rfl⟩
  rw [mul_comm]
  exact d.mul_mem_left _ hu

open scoped Matrix in
/-- Principal matrix level with congruence ideals in the integer subring supplies the exact
coefficient congruence needed for the Bessel character on the original lattice. -/
theorem gluedPrincipal_from_matrix_level [Fintype ι] (O : Subring K) (π : Kˣ) (d : Ideal O)
    (M : (Matrix (ι ⊕ Bool) (ι ⊕ Bool) K)ˣ) (hM : principalIntegralLevel O d M) :
    firstCoordinatesPrincipal O π d (gluedMatrixAction π (M : Matrix (ι ⊕ Bool) (ι ⊕ Bool) K)) := by
  intro a ha i
  let x := gluedCoordinateVector a
  have hx (j : ι ⊕ Bool) : x j ∈ O := by
    rcases j with j | b
    · exact ha.1 j
    · cases b
      · exact ha.2.1
      · exact ha.2.2
  have heq : ((gluedChart π).symm (gluedMatrixAction π (M : Matrix (ι ⊕ Bool) (ι ⊕ Bool) K)
      (gluedChart π a))).1 i - a.1 i =
      (((↑M : Matrix (ι ⊕ Bool) (ι ⊕ Bool) K) - 1) *ᵥ x) (.inl i) := by
    simp only [gluedMatrixAction, Equiv.symm_apply_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
    rfl
  rw [heq]
  change (∑ j, ((↑M : Matrix (ι ⊕ Bool) (ι ⊕ Bool) K) - 1) (.inl i) j * x j) ∈
    idealImageAddSubgroup O d
  exact (idealImageAddSubgroup O d).sum_mem (fun j _ => idealImage_mul_right O d (hM _ _) (hx j))

theorem gluedPrincipal_matrix_character_trivial [Fintype ι] (O : Subring K) (π : Kˣ) (d : Ideal O)
    (mark : Fin (n+1) → ι) (hinj : Function.Injective mark)
    (M : (Matrix (ι ⊕ Bool) (ι ⊕ Bool) K)ˣ) (hM : principalIntegralLevel O d M)
    (additive : K → ℂ) (den : Kˣ)
    (hconductor : ∀ x ∈ idealImage O d, markedRootPhase additive den x = 1) :
    markedRootPhase additive den (gluedSimpleRootSum mark (gluedMatrixAction π
      (M : Matrix (ι ⊕ Bool) (ι ⊕ Bool) K))) = 1 :=
  gluedPrincipal_character_trivial O π d mark hinj _
    (gluedPrincipal_from_matrix_level O π d M hM) additive den hconductor

omit [StarRing K] in
/-- The arithmetic modulus cancels the `M` in the signed root phase. The remaining argument
is in the inverse different when the remaining factor is integral. -/
theorem markedRootPhase_mul_modulus (additive : K → ℂ) (M δ : Kˣ) (a : K) :
    markedRootPhase additive (M*δ) ((M : K)*a) = additive (-(↑δ⁻¹ : K) * a) := by
  unfold markedRootPhase
  congr 1
  simp only [mul_inv_rev, Units.val_mul]
  rw [neg_mul, neg_mul, mul_assoc (↑δ⁻¹ : K), ← mul_assoc (↑M⁻¹ : K), M.inv_mul, one_mul]

#print axioms gluedSimpleRootSum_principal
#print axioms gluedPrincipal_character_trivial
#print axioms gluedPrincipal_matrix_character_trivial
#print axioms markedRootPhase_mul_modulus

end LiuGluedFactors
