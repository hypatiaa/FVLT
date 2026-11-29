import FVLTFullPrimeCoordinateStatesV1

namespace FVLT.PrimeCoordinateMovesV1
open DivisorAtlasV1 FinitePrimeProductV1 FiniteMatrixAdjointV1 FullPrimeCoordinateStatesV1
open ArithmeticMovesV1 DivisorSpinNormalizationV1 DivisorNormalizedAdjointV1
noncomputable section
variable {N : ℕ} [NeZero N]

def up (p : PrimeIndex N) (b : Box N) (h : (b p).val<N.factorization p.val) : Box N :=
  Function.update b p ⟨(b p).val+1,by omega⟩
def down (p : PrimeIndex N) (b : Box N) (h : 0<(b p).val) : Box N :=
  Function.update b p ⟨(b p).val-1,by have := (b p).isLt; omega⟩
def edgeCoefficient (p : PrimeIndex N) (b : Box N) : ℝ :=
  Real.sqrt (SpinProductWeightsV1.edge (N.factorization p.val) (b p).val:ℝ)

def raiseMatrix (p : PrimeIndex N) : Matrix (Box N) (Box N) ℂ :=
  fun b c => if h : (c p).val<N.factorization p.val then
    if b=up p c h then (edgeCoefficient p c:ℂ) else 0 else 0
def lowerMatrix (p : PrimeIndex N) : Matrix (Box N) (Box N) ℂ :=
  fun b c => if h : 0<(c p).val then
    if b=down p c h then (edgeCoefficient p (down p c h):ℂ) else 0 else 0
def coordinateRaising (p : PrimeIndex N) := action (raiseMatrix p)
def coordinateLowering (p : PrimeIndex N) := action (lowerMatrix p)

omit [NeZero N] in
theorem coordinate_raise_basis (p : PrimeIndex N) (b : Box N) (h : (b p).val<N.factorization p.val) :
    coordinateRaising p (basis b)=(edgeCoefficient p b:ℂ) • basis (up p b h) := by
  funext c
  rw [coordinateRaising,action_basis]
  by_cases he : c=up p b h <;> simp [raiseMatrix,h,basis,he]

omit [NeZero N] in
theorem coordinate_raise_blocked (p : PrimeIndex N) (b : Box N) (h : ¬(b p).val<N.factorization p.val) :
    coordinateRaising p (basis b)=0 := by
  funext c; rw [coordinateRaising,action_basis]; simp [raiseMatrix,h]

omit [NeZero N] in
theorem coordinate_lower_basis (p : PrimeIndex N) (b : Box N) (h : 0<(b p).val) :
    coordinateLowering p (basis b)=(edgeCoefficient p (down p b h):ℂ) • basis (down p b h) := by
  funext c
  rw [coordinateLowering,action_basis]
  by_cases he : c=down p b h <;> simp [lowerMatrix,h,basis,he]

omit [NeZero N] in
theorem coordinate_lower_blocked (p : PrimeIndex N) (b : Box N) (h : ¬0<(b p).val) :
    coordinateLowering p (basis b)=0 := by
  funext c; rw [coordinateLowering,action_basis]; simp [lowerMatrix,h]

theorem actual_up (p : PrimeIndex N) (d : Divisor N)
    (h : ColoredMovesV1.CanRaise (coordinates (NeZero.ne N) d) p.val) :
    coordinateEquiv (ArithmeticMovesV1.raise (NeZero.ne N) (index_prime p) d h)=
      up p (coordinateEquiv d) h := by
  funext q
  apply Fin.ext
  have he := congrFun (factorization_prime_step (NeZero.ne N) (index_prime p) d
    (ArithmeticMovesV1.raise (NeZero.ne N) (index_prime p) d h) rfl) q.val
  simp only [coordinates,ColoredMovesV1.rawRaise] at he
  by_cases hq : q=p
  · subst q
    simp only [up,Function.update_self]
    change (ArithmeticMovesV1.raise (NeZero.ne N) (index_prime p) d h).val.factorization p.val=d.val.factorization p.val+1
    simpa using he
  · have hv : q.val≠p.val := fun hh => hq (Subtype.ext hh)
    simp only [up,Function.update_of_ne hq]
    change (ArithmeticMovesV1.raise (NeZero.ne N) (index_prime p) d h).val.factorization q.val=d.val.factorization q.val
    simpa only [hv,↓reduceIte] using he

theorem actual_down (p : PrimeIndex N) (d : Divisor N) (h : p.val ∣ d.val) :
    coordinateEquiv (ArithmeticMovesV1.lower d h)=
      down p (coordinateEquiv d) (lower_coordinate_admissible (NeZero.ne N) (index_prime p) d h) := by
  funext q
  apply Fin.ext
  have he := congrFun (coordinates_lower (NeZero.ne N) (index_prime p) d h) q.val
  simp only [coordinates,ColoredMovesV1.rawLower] at he
  by_cases hq : q=p
  · subst q
    simp only [down,Function.update_self]
    change (ArithmeticMovesV1.lower d h).val.factorization p.val=d.val.factorization p.val-1
    simpa using he
  · have hv : q.val≠p.val := fun hh => hq (Subtype.ext hh)
    simp only [down,Function.update_of_ne hq]
    change (ArithmeticMovesV1.lower d h).val.factorization q.val=d.val.factorization q.val
    simpa only [hv,↓reduceIte] using he

theorem raising_intertwines (p : PrimeIndex N) :
    stateEquiv.toLinearMap ∘ₗ raising p.val=coordinateRaising p ∘ₗ stateEquiv.toLinearMap := by
  apply DivisorLadderEmbeddingV1.linear_eq_on_basis
  intro d
  change stateEquiv (raising p.val (basis d))=coordinateRaising p (stateEquiv (basis d))
  rw [state_basis]
  by_cases h : ColoredMovesV1.CanRaise (coordinates (NeZero.ne N) d) p.val
  · rw [raising_actual (index_prime p) d h,map_smul,state_basis,actual_up p d h,
      coordinate_raise_basis p (coordinateEquiv d) h]
    rfl
  · have hb := mt (canRaise_iff_mul_dvd (NeZero.ne N) (index_prime p) d).mpr h
    rw [raising_blocked p.val d hb,map_zero,coordinate_raise_blocked p (coordinateEquiv d) h]

theorem lowering_intertwines (p : PrimeIndex N) :
    stateEquiv.toLinearMap ∘ₗ lowering p.val=coordinateLowering p ∘ₗ stateEquiv.toLinearMap := by
  apply DivisorLadderEmbeddingV1.linear_eq_on_basis
  intro d
  change stateEquiv (lowering p.val (basis d))=coordinateLowering p (stateEquiv (basis d))
  rw [state_basis]
  by_cases h : p.val ∣ d.val
  · have hc := lower_coordinate_admissible (NeZero.ne N) (index_prime p) d h
    rw [lowering_actual (index_prime p) d h,map_smul,state_basis,actual_down p d h,
      coordinate_lower_basis p (coordinateEquiv d) hc]
    rw [← actual_down p d h]
    rfl
  · have hc : ¬0<(coordinateEquiv d p).val := by
      intro hc
      apply h
      exact ((index_prime p).dvd_iff_one_le_factorization (divisor_ne_zero (NeZero.ne N) d)).mpr hc
    rw [lowering_blocked p.val d h,map_zero,coordinate_lower_blocked p (coordinateEquiv d) hc]

end
end FVLT.PrimeCoordinateMovesV1
