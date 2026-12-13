import FVLT.Prime

/- The two inputs below are local theorem parameters, not project axioms. -/
open IntermediateField Set
namespace FVLT

theorem via_full
    (h : ∀ (d : ℕ) (z : Fin d → ℂ), LinearIndependent ℚ z →
      (d : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ (range z ∪ range (Complex.exp ∘ z))))
    {m n : Type} [Finite m] [Fintype n] (p : n ↪ Nat.Primes) (A : Matrix m (Option n) ℚ) :
    Algebra.trdeg ℚ (adjoin ℚ (range (lifts A (coords p)))) = (A.rank : Cardinal) :=
  prime_rank (of_schanuel h) p A

theorem via_logs
    (h : ∀ (ι : Type) (x : ι → ℂ), (∀ i, Complex.exp (x i) ∈ algebraicClosure ℚ ℂ) →
      LinearIndependent ℚ x → AlgebraicIndependent (algebraicClosure ℚ ℂ) x)
    {m n : Type} [Finite m] [Fintype n] (p : n ↪ Nat.Primes) (A : Matrix m (Option n) ℚ) :
    Algebra.trdeg ℚ (adjoin ℚ (range (lifts A (coords p)))) = (A.rank : Cardinal) :=
  prime_rank (of_log_independence h) p A

end FVLT
#print axioms FVLT.via_full
#print axioms FVLT.via_logs
