import FVLT.Prime
import OAI.NumberTheory.Transcendence.MixedTate.NumericalPeriods

open IntermediateField Set
namespace FVLT

theorem rank_from_logs {m n : Type} [Finite m] [Fintype n]
    (p : n ↪ Nat.Primes) (A : Matrix m (Option n) ℚ) :
    Algebra.trdeg ℚ (adjoin ℚ (range (lifts A (coords p)))) = (A.rank : Cardinal) :=
  prime_rank (of_log_independence OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_logarithms) p A

end FVLT
#print axioms FVLT.rank_from_logs
