import FVLT.Prime
import OAI.NumberTheory.Transcendence.Schanuel

open IntermediateField Set
namespace FVLT

theorem rank_from_schanuel {m n : Type} [Finite m] [Fintype n]
    (p : n ↪ Nat.Primes) (A : Matrix m (Option n) ℚ) :
    Algebra.trdeg ℚ (adjoin ℚ (range (lifts A (coords p)))) = (A.rank : Cardinal) :=
  prime_rank (of_schanuel OAI.NumberTheory.Transcendence.schanuel) p A

end FVLT
#print axioms FVLT.rank_from_schanuel
