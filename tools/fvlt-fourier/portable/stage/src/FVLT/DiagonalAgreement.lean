import FVLT.FiniteObservation

/-! Coordinate agreement in the prime cube and the two witness quantifiers. -/
open Set
namespace FVLT.PrimeBoundary

def agree (s : Finset Nat.Primes) : Set (Cube × Cube) :=
  {z | observe s z.1 = observe s z.2}

theorem singleton_agreement (x y : Cube) (p : Nat.Primes) :
    (x,y) ∈ agree {p} ↔ x p = y p := by
  constructor
  · intro h
    exact congrFun (show observe {p} x = observe {p} y from h) ⟨p, by simp⟩
  · intro h
    change observe {p} x = observe {p} y
    funext q
    change x q.val = y q.val
    rwa [Finset.mem_singleton.mp q.property]

theorem singleton_diagonal : (⋂ p : Nat.Primes, agree {p}) = diagonal Cube := by
  ext ⟨x,y⟩
  simp only [mem_iInter, singleton_agreement, mem_diagonal_iff]
  exact funext_iff.symm

theorem window_diagonal : (⋂ s : Finset Nat.Primes, agree s) = diagonal Cube := by
  ext ⟨x,y⟩
  rw [mem_iInter, mem_diagonal_iff]
  constructor
  · exact fun h => funext fun p => (singleton_agreement x y p).mp (h {p})
  · change x = y → _
    rintro rfl s
    exact rfl

theorem varying_witness (X : Set Cube) (x : Cube) :
    (∀ s, ∃ y ∈ X, (x,y) ∈ agree s) ↔ x ∈ closure X := by
  rw [closure_iff_observations]
  simp only [patterns, mem_image, agree, mem_ofPred_eq, eq_comm]

theorem fixed_witness (X : Set Cube) (x : Cube) :
    (∃ y ∈ X, ∀ s, (x,y) ∈ agree s) ↔ x ∈ X := by
  simp only [← mem_iInter, window_diagonal, mem_diagonal_iff]
  simp

end FVLT.PrimeBoundary
#print axioms FVLT.PrimeBoundary.singleton_agreement
#print axioms FVLT.PrimeBoundary.singleton_diagonal
#print axioms FVLT.PrimeBoundary.window_diagonal
#print axioms FVLT.PrimeBoundary.varying_witness
#print axioms FVLT.PrimeBoundary.fixed_witness
