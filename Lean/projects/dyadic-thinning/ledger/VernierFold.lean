import DistinctProducts
open Finset ArithmeticFunction
namespace VernierFold
def phase (n : ℕ) := min (n%72) (71-n%72)
def clock (n : ℕ) : ℤ := if n%72 < 36 then 1 else -1
theorem reflect (n : ℕ) : phase (71-n%72) = phase n ∧ clock (71-n%72) = -clock n := by
  unfold phase clock
  rw [Nat.mod_eq_of_lt (show 71-n%72 < 72 by omega)]
  split_ifs <;> omega
theorem period (n : ℕ) : phase (n+72) = phase n ∧ clock (n+72) = clock n := by
  simp [phase,clock]
theorem edge (d a b r n m : ℕ) (ha : a.Coprime r) (hb : b.Coprime r)
    (same : phase n = phase m)
    (opp : clock n * moebius a = -(clock m * moebius b)) (i : ℕ) :
    (if phase n = i then moebius d * clock n * moebius (a*r) else 0) +
    (if phase m = i then moebius d * clock m * moebius (b*r) else 0) = 0 := by
  rw [same,StopRule.stripped a r ha, StopRule.stripped b r hb]
  split
  · linear_combination moebius d * moebius r * opp
  · rfl
theorem vector (U R : Finset ℕ) (sub : R ⊆ U) (τ : ℕ → ℕ) (v : ℕ → ℕ → ℤ)
    (pairs : ∀ b ∈ U \ R, τ b ∈ U \ R ∧ τ (τ b) = b ∧ τ b ≠ b ∧
      ∀ i, v (τ b) i + v b i = 0) (i : ℕ) :
    (∑ b ∈ U, v b i) = ∑ b ∈ R, v b i := by
  have e : (∑ b ∈ U \ R, v b i) = ∑ b ∈ U \ R, -v b i := by
    refine sum_bij (fun b _ => τ b) (fun b h => (pairs b h).1) ?_ ?_ ?_
    · intro b h c k eq
      exact (pairs b h).2.1.symm.trans ((congrArg τ eq).trans (pairs c k).2.1)
    · intro b h
      exact ⟨τ b,(pairs b h).1,(pairs b h).2.1⟩
    · intro b h
      have := (pairs b h).2.2.2 i
      omega
  rw [sum_neg_distrib] at e
  have := sum_sdiff (f := fun b => v b i) sub
  omega
#print axioms reflect
#print axioms period
#print axioms edge
#print axioms vector
end VernierFold
