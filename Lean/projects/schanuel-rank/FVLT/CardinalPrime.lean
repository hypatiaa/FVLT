import FVLT.CardinalRank

open OAI.NumberTheory.Transcendence IntermediateField Set Module
open scoped Cardinal
noncomputable section
namespace FVLT

abbrev PrimeRow := Option Nat.Primes →₀ ℚ

/-- The none coordinate is πi. Each some p contributes log p. -/
def primeCoords : Option Nat.Primes → ℂ := coords id

theorem primeCoords_li : LinearIndependent ℚ primeCoords :=
  coords_li (Function.Embedding.refl Nat.Primes)

theorem primeRow_exp (v : PrimeRow) :
    Complex.exp (Finsupp.linearCombination ℚ primeCoords v) ∈ algebraicClosure ℚ ℂ := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  apply (mem_logSpace _).mp
  refine logSpace.sum_mem fun j _ => logSpace.smul_mem _ ?_
  cases j with
  | none => simp [primeCoords, coords, Complex.exp_pi_mul_I]
  | some p => exact primeLog_mem_logSpace p

/-- The cardinal dimension of any prime row span is at most aleph zero.
This bound on the coefficient space is unconditional. -/
theorem prime_span_le {ι : Type} (a : ι → PrimeRow) :
    Module.rank ℚ (Submodule.span ℚ (range a)) ≤ ℵ₀ := by
  refine (Submodule.rank_le _).trans ?_
  change Module.rank ℚ (Option Nat.Primes →₀ ℚ) ≤ ℵ₀
  rw [rank_finsupp_self, Cardinal.lift_id, Cardinal.mk_eq_aleph0]

theorem prime_cardinal_rank (H : LogRank) {ι : Type} (a : ι → PrimeRow) :
    Algebra.trdeg ℚ (adjoin ℚ (range (sparseLifts a primeCoords))) =
      Module.rank ℚ (Submodule.span ℚ (range a)) :=
  cardinal_rank_identity H a primeCoords primeCoords_li primeRow_exp

theorem cardinal_via_schanuel (H : SchanuelBound) {ι : Type} (a : ι → PrimeRow) :
    Algebra.trdeg ℚ (adjoin ℚ (range (sparseLifts a primeCoords))) =
      Module.rank ℚ (Submodule.span ℚ (range a)) :=
  prime_cardinal_rank (of_schanuel H) a

theorem cardinal_via_logs (H : LogIndependence) {ι : Type} (a : ι → PrimeRow) :
    Algebra.trdeg ℚ (adjoin ℚ (range (sparseLifts a primeCoords))) =
      Module.rank ℚ (Submodule.span ℚ (range a)) :=
  prime_cardinal_rank (of_log_independence H) a

/-- Exact infinite example, using the whole family of prime logs and πi. -/
theorem primeCoords_aleph0 (H : LogRank) :
    Algebra.trdeg ℚ (adjoin ℚ (range primeCoords)) = ℵ₀ := by
  have he : ∀ j, Complex.exp (primeCoords j) ∈ algebraicClosure ℚ ℂ := by
    intro j
    apply (mem_logSpace _).mp
    cases j with
    | none => simp [primeCoords, coords, Complex.exp_pi_mul_I]
    | some p => exact primeLog_mem_logSpace p
  rw [trdeg_range _ (independent_of_logRank H primeCoords he primeCoords_li),
    Cardinal.mk_eq_aleph0]

end FVLT
#print axioms FVLT.prime_span_le
#print axioms FVLT.cardinal_via_schanuel
#print axioms FVLT.cardinal_via_logs
#print axioms FVLT.primeCoords_aleph0
