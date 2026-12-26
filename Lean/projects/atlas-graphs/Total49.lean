import Progression49
import IsolatedCriterion49
open Rank49 Balance49 Progression49 IsolatedCriterion49
namespace Total49
theorem identify (X : ℕ) : isolatedSet X = iso X := by
  ext n
  simp only [isolatedSet,iso,Finset.mem_filter,not_exists]

theorem below (finite : SieveInput) (ap : GroupedAP) (X : ℕ) (hx : 1 < X) :
    (isolatedCount X : ℝ) < Real.sqrt X := by
  have h : (isolatedCount X)^2 < X := by
    rw [isolatedCount,identify]
    exact Progression49.strict finite ap X hx
  apply Real.lt_sqrt_of_sq_lt
  exact_mod_cast h

theorem uniformCost (finite : SieveInput) (ap : GroupedAP) (X : ℕ) :
    (isolatedCount X : ℝ) ≤ Real.sqrt X := by
  by_cases h : 1 < X
  · exact (below finite ap X h).le
  interval_cases X
  · simp [isolatedCount,isolatedSet,MicaPacking48.okSet]
  · simpa only [Nat.cast_one] using isolatedCount_one.2.1
#print axioms identify
#print axioms below
#print axioms uniformCost
end Total49

