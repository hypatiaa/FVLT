import FVLTFinitePrimeProductV1

/-! Full bridge to the earlier function-valued capped coordinate interface. -/
namespace FVLT.CoordinateEquivalenceV1
open DivisorAtlasV1 FinitePrimeProductV1 ArithmeticMovesV1
noncomputable section

def restrictColored {N : ℕ} (v : ColoredMovesV1.Vertex N.factorization) : Box N :=
  fun p => ⟨v.value p.val,Nat.lt_succ_of_le (v.bounded p.val)⟩

def extendColored {N : ℕ} (v : Box N) : ColoredMovesV1.Vertex N.factorization :=
  ⟨(extend v).val,fun p => (extend v).property p⟩

theorem restrict_extend {N : ℕ} (v : Box N) : restrictColored (extendColored v) = v := by
  funext p
  apply Fin.ext
  exact extend_at v p

theorem extend_restrict {N : ℕ} (v : ColoredMovesV1.Vertex N.factorization) :
    extendColored (restrictColored v) = v := by
  apply ColoredMovesV1.vertex_ext
  intro p
  change extendValues (restrictColored v) p = v.value p
  by_cases h : p ∈ N.factorization.support
  · rw [extendValues,dite_eq_left h]
    rfl
  · have hz : N.factorization p = 0 := Finsupp.notMem_support_iff.mp h
    have hv : v.value p = 0 := Nat.eq_zero_of_le_zero (hz ▸ v.bounded p)
    rw [extendValues,dite_eq_right h,hv]

def coloredBoxEquiv (N : ℕ) : ColoredMovesV1.Vertex N.factorization ≃ Box N where
  toFun := restrictColored
  invFun := extendColored
  left_inv := extend_restrict
  right_inv := restrict_extend

theorem restrict_coordinates {N : ℕ} (hN : N ≠ 0) (d : Divisor N) :
    restrictColored (coordinates hN d) = divisorBoxIso hN d := rfl

def coordinateEquiv {N : ℕ} (hN : N ≠ 0) :
    Divisor N ≃ ColoredMovesV1.Vertex N.factorization where
  toFun := coordinates hN
  invFun v := (divisorBoxIso hN).symm (restrictColored v)
  left_inv d := by
    apply (divisorBoxIso hN).injective
    exact (divisorBoxIso hN).apply_symm_apply _
  right_inv v := by
    apply (coloredBoxEquiv N).injective
    change restrictColored (coordinates hN _) = restrictColored v
    rw [restrict_coordinates]
    exact (divisorBoxIso hN).apply_symm_apply _

theorem coordinates_surjective {N : ℕ} (hN : N ≠ 0) :
    Function.Surjective (coordinates hN) := (coordinateEquiv hN).surjective

theorem reconstruct_value {N : ℕ} (hN : N ≠ 0)
    (v : ColoredMovesV1.Vertex N.factorization) :
    (coordinateEquiv hN).symm v = decode (extend (restrictColored v)) := rfl

end
end FVLT.CoordinateEquivalenceV1
