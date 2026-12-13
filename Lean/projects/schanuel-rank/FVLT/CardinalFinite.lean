import FVLT.CardinalRank

open Set Module
noncomputable section
namespace FVLT

variable {m n : Type} [Fintype n]

def sparseRows (A : Matrix m n ℚ) : m → n →₀ ℚ :=
  (Finsupp.linearEquivFunOnFinite ℚ ℚ n).symm ∘ A.row

theorem finite_lifts_agree (A : Matrix m n ℚ) (x : n → ℂ) :
    sparseLifts (sparseRows A) x = lifts A x := by
  funext i
  exact Finsupp.linearCombination_eq_fintype_linearCombination_apply ℚ x (A.row i)

/-- No transcendence hypothesis is needed for the finite rank comparison. -/
theorem finite_rank_agrees [Finite m] (A : Matrix m n ℚ) :
    Module.rank ℚ (Submodule.span ℚ (range (sparseRows A))) = (A.rank : Cardinal) := by
  let e := (Finsupp.linearEquivFunOnFinite ℚ ℚ n).symm
  change Module.rank ℚ (Submodule.span ℚ (range (e.toLinearMap ∘ A.row))) = _
  rw [Set.range_comp, ← Submodule.map_span, e.rank_map_eq,
    Matrix.rank_eq_finrank_span_row, finrank_eq_rank]

end FVLT
#print axioms FVLT.finite_lifts_agree
#print axioms FVLT.finite_rank_agrees
