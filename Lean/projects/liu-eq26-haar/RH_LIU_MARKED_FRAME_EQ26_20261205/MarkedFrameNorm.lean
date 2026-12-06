import UnitPivotPlaces
import MarkedOrbitTraceMatch
import QuadraticIntegralTrace

/-! The two exceptional columns in §10.2 have coordinates `(s,t)` for
`s u + t v`. The remaining entries use the unchanged orthogonal Gram block. -/

open Function Set Matrix MeasureTheory
open scoped Matrix

namespace Liu.Eq26TopFloor

open Liu.NonsplitUnitary Liu.NonsplitTrace

section Matrix

variable {R : Type*} [CommRing R] [StarRing R] {n : ℕ}

/-- The order is `u`, `v`, and the original orthogonal basis. -/
def markedFrameGram (B : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n+2)) (Fin (n+2)) R :=
  fun i j => Fin.cases (Fin.cases 0 (Fin.cases 1 (fun _ => 0)) j)
    (Fin.cases (Fin.cases 1 (fun _ => 0) j)
      (fun i' => Fin.cases 0 (Fin.cases 0 (B i')) j)) i

omit [StarRing R] in
theorem markedFrameGram_mate (B : Matrix (Fin n) (Fin n) R) (i : Fin (n+2)) :
    markedFrameGram B i 0 = if i = Fin.succ 0 then 1 else 0 := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · simp [markedFrameGram, Ne.symm (Fin.succ_ne_zero _),
      -Fin.succ_zero_eq_one, -Fin.succ_zero_eq_one']
  · simp [markedFrameGram, -Fin.succ_zero_eq_one, -Fin.succ_zero_eq_one']
  · have hn : k.succ.succ ≠ (0 : Fin (n+1)).succ := by
      intro h
      have hh := congrArg Fin.val h
      simp only [Fin.val_succ, Fin.val_zero] at hh
      omega
    simp [markedFrameGram, hn, -Fin.succ_zero_eq_one, -Fin.succ_zero_eq_one']

theorem markedFrameGram_hermitian (B : Matrix (Fin n) (Fin n) R) (hB : Bᴴ = B) :
    (markedFrameGram B)ᴴ = markedFrameGram B := by
  ext i j
  have hb (a b : Fin n) : star (B b a) = B a b := congrFun (congrFun hB a) b
  refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun i'' => ?_) i') i <;>
    refine Fin.cases ?_ (fun j' => Fin.cases ?_ (fun j'' => ?_) j') j <;>
    simp [markedFrameGram, hb, -Fin.succ_zero_eq_one, -Fin.succ_zero_eq_one']

end Matrix

section Norm

variable {K L : Type*} [Field K] [NontriviallyNormedField L] [StarRing L] [Algebra K L]

/-- The two marked entries contribute the conjugate pair in the norm. -/
theorem markedFrameGram_norm (B : Matrix (Fin n) (Fin n) L) (f : Fin (n+2) → L) :
    hermitianNorm (markedFrameGram B) f =
      star (f (Fin.succ 0)) * f 0 + star (star (f (Fin.succ 0)) * f 0) +
        hermitianNorm B (fun j : Fin n => f j.succ.succ) := by
  have h0 : (markedFrameGram B *ᵥ f) 0 = f (Fin.succ 0) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, markedFrameGram, -Fin.succ_zero_eq_one, -Fin.succ_zero_eq_one']
  have h1 : (markedFrameGram B *ᵥ f) (Fin.succ 0) = f 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, markedFrameGram, -Fin.succ_zero_eq_one, -Fin.succ_zero_eq_one']
  have hm (i : Fin n) : (markedFrameGram B *ᵥ f) i.succ.succ =
      (B *ᵥ fun j : Fin n => f j.succ.succ) i := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, markedFrameGram]
  simp only [hermitianNorm, dotProduct, Fin.sum_univ_succ, Pi.star_apply,
    h0, h1, hm, star_mul, star_star]
  ring

omit [Algebra K L] in
theorem star_hermitianNorm {I : Type*} [Fintype I] (B : Matrix I I L)
    (hB : Bᴴ = B) (x : I → L) : star (hermitianNorm B x) = hermitianNorm B x := by
  have hb (i j : I) : star (B j i) = B i j := congrFun (congrFun hB i) j
  simp only [hermitianNorm, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
    star_sum, star_mul, star_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hb]
  ring

/-- Descend the orthogonal norm using the actual quadratic trace. -/
noncomputable def markedResidualNorm (B : Matrix (Fin n) (Fin n) L) (x : Fin n → L) : K :=
  (Algebra.trace K L (hermitianNorm B x)) / 2

theorem markedResidualNorm_map [CharZero K] (B : Matrix (Fin n) (Fin n) L)
    (hB : Bᴴ = B) (ht : ∀ x : L, algebraMap K L (Algebra.trace K L x) = x + star x)
    (x : Fin n → L) : algebraMap K L (markedResidualNorm (K := K) B x) = hermitianNorm B x := by
  have htwo : (2 : L) ≠ 0 := by
    intro h
    exact (two_ne_zero : (2 : K) ≠ 0) ((algebraMap K L).injective
      (by simpa only [map_ofNat, map_zero] using h))
  rw [markedResidualNorm, map_div₀, ht, star_hermitianNorm B hB, map_ofNat, ← two_mul]
  exact mul_div_cancel_left₀ _ htwo

end Norm

section MeasuredNorm

variable {K L : Type*} [NontriviallyNormedField K] [NontriviallyNormedField L]
  [StarRing L] [NormedAlgebra K L] [FiniteDimensional K L] [MeasurableSpace L]

/-- The norm value in the original marked frame, now valued in the fixed
field. Coordinate deletion puts the hyperbolic pivot first. -/
noncomputable def markedFrameValue (B : Matrix (Fin n) (Fin n) L) : (Fin (n+2) → L) → K :=
  markedQuadricNorm (Algebra.trace K L) (markedResidualNorm B) ∘ markedAmbientCoordinates 0 0

omit [FiniteDimensional K L] in
theorem markedFrameValue_map [CharZero K] (B : Matrix (Fin n) (Fin n) L)
    (hB : Bᴴ = B) (ht : ∀ x : L, algebraMap K L (Algebra.trace K L x) = x + star x)
    (f : Fin (n+2) → L) : algebraMap K L (markedFrameValue (K := K) B f) =
      hermitianNorm (markedFrameGram B) f := by
  change algebraMap K L (Algebra.trace K L (star (f (Fin.succ 0)) * f 0) +
    markedResidualNorm B (fun i : Fin n => f i.succ.succ)) = _
  rw [map_add, ht, markedResidualNorm_map B hB ht, markedFrameGram_norm]

variable [MeasurableSpace K] [BorelSpace K] [BorelSpace L]
  [SecondCountableTopology L] [CompleteSpace K] [ContinuousStar L]

omit [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L] in
theorem continuous_hermitianNorm {I : Type*} [Fintype I] (B : Matrix I I L) :
    Continuous (hermitianNorm B) := by
  unfold hermitianNorm dotProduct
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).star.mul
    ((continuous_apply i).comp (continuous_const.matrix_mulVec continuous_id))

omit [MeasurableSpace K] [BorelSpace K] [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L] in
theorem continuous_markedResidualNorm (B : Matrix (Fin n) (Fin n) L) :
    Continuous (markedResidualNorm (K := K) B) :=
  ((Algebra.trace K L).continuous_of_finiteDimensional.comp (continuous_hermitianNorm B)).div_const _

theorem measurable_markedQuadricNorm (B : Matrix (Fin n) (Fin n) L) :
    Measurable (markedQuadricNorm (Algebra.trace K L) (markedResidualNorm B)) := by
  apply Continuous.measurable
  exact ((Algebra.trace K L).continuous_of_finiteDimensional.comp
      ((continuous_fst.comp continuous_fst).star.mul continuous_snd)).add
    ((continuous_markedResidualNorm B).comp (continuous_snd.comp continuous_fst))

end MeasuredNorm

#print axioms markedFrameGram_hermitian
#print axioms markedFrameGram_norm
#print axioms markedResidualNorm_map
#print axioms markedFrameValue_map
#print axioms measurable_markedQuadricNorm

end Liu.Eq26TopFloor
