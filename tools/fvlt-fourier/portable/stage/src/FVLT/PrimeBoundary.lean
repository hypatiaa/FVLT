import FVLT.SquarefreeCube

open Set Cardinal
namespace FVLT.PrimeBoundary

/-- Each prime gives a distinct squarefree characteristic function. -/
theorem squarefree_image_card : #(range bits) = ℵ₀ := by
  have hc : Countable (range bits) := bits_countable
  let f : Nat.Primes → range bits :=
    fun p => ⟨bits (encode {p}), mem_range_self _⟩
  have hf : Function.Injective f := by
    intro p q h
    have e : bits (encode {p}) = bits (encode {q}) := congrArg Subtype.val h
    have hp := (bits_encode {p} p).mpr (Finset.mem_singleton_self p)
    rw [e, bits_encode, Finset.mem_singleton] at hp
    exact hp
  have hi := Infinite.of_injective f hf
  exact mk_eq_aleph0 _

/-- The three cardinal and density claims in one statement. -/
theorem prime_boundary :
    #Sparse = ℵ₀ ∧ #ProductSpace = 𝔠 ∧ #Cube = 𝔠 ∧ #(Set Nat.Primes) = 𝔠 ∧
    Function.Injective bits ∧
    range bits = {x : Cube | {p | x p = true}.Finite} ∧
    #(range bits) = ℵ₀ ∧ Dense (range bits) :=
  ⟨sparse_card, product_card, cube_card, subsets_card, bits_injective, bits_range,
    squarefree_image_card, squarefree_dense⟩

end FVLT.PrimeBoundary
#print axioms FVLT.PrimeBoundary.squarefree_image_card
#print axioms FVLT.PrimeBoundary.prime_boundary
