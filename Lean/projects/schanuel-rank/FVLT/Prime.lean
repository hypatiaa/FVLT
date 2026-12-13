import FVLT.Rank
import OAI.NumberTheory.Transcendence.Shared.PrimeLogs

open OAI.NumberTheory.Transcendence IntermediateField Set
noncomputable section
namespace FVLT

/-- The coefficient of none counts half-turns. -/
def coords {n : Type} (p : n → Nat.Primes) : Option n → ℂ :=
  fun j => j.elim ((Real.pi : ℂ) * Complex.I) (primeLog ∘ p)

variable {m n : Type} [Finite m] [Fintype n]

omit [Fintype n] in
theorem coords_li (p : n ↪ Nat.Primes) : LinearIndependent ℚ (coords p) := by
  let u : Option n → ℚˣ := fun j => j.elim (Units.mk0 (1/2 : ℚ) (by norm_num)) (fun _ => 1)
  have h := (linearIndependent_tatePeriod_primeLog.comp (Option.map p)
    (Option.map_injective p.injective)).units_smul u
  convert h using 1
  funext j
  cases j <;> simp [coords, u, tatePeriod, Units.smul_def, Rat.smul_def]
  ring

theorem coords_exp (p : n ↪ Nat.Primes) (v : Option n → ℚ) :
    Complex.exp (Fintype.linearCombination ℚ (coords p) v) ∈ algebraicClosure ℚ ℂ := by
  rw [Fintype.linearCombination_apply]
  apply (mem_logSpace _).mp
  refine logSpace.sum_mem fun j _ => logSpace.smul_mem _ ?_
  cases j with
  | none => simp [coords, Complex.exp_pi_mul_I]
  | some i => exact primeLog_mem_logSpace (p i)

theorem prime_rank (H : LogRank) (p : n ↪ Nat.Primes)
    (A : Matrix m (Option n) ℚ) :
    Algebra.trdeg ℚ (adjoin ℚ (range (lifts A (coords p)))) = (A.rank : Cardinal) :=
  rank_identity H A _ (coords_li p) (coords_exp p)

end FVLT
#print axioms FVLT.prime_rank
