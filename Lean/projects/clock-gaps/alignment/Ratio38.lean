import Init

namespace MicaRatio38

/-! ### 1. Exact Gapwise 1 : -2 : 1 Residual Identity: A + D = F -/

theorem gapwise_A_plus_D_eq_F (PP PC CC : Int) :
    (PC + 2 * PP) + (CC - PP) = PP + PC + CC := by
  omega

/-! ### 2. Exact Prime-Conditioned Neighbor Identity: A = PC + 2*PP = -sum_{u prime} mu(v) - sum_{v prime} mu(u) -/

structure PairItem where
  pu : Bool
  pv : Bool
  muU : Int
  muV : Int
  hpu : pu = true → muU = -1
  hpv : pv = true → muV = -1

def sumPP : List PairItem → Int
  | [] => 0
  | x :: xs => (if x.pu && x.pv then x.muU * x.muV else 0) + sumPP xs

def sumPC : List PairItem → Int
  | [] => 0
  | x :: xs => (if x.pu != x.pv then x.muU * x.muV else 0) + sumPC xs

def sumPrimeNbr : List PairItem → Int
  | [] => 0
  | x :: xs =>
      (if x.pu then -x.muV else 0) + (if x.pv then -x.muU else 0) + sumPrimeNbr xs

theorem prime_conditioned_neighbor_identity :
    ∀ xs : List PairItem, sumPC xs + 2 * sumPP xs = sumPrimeNbr xs
  | [] => rfl
  | x :: xs => by
    have ih := prime_conditioned_neighbor_identity xs
    simp only [sumPC, sumPP, sumPrimeNbr]
    cases h1 : x.pu <;> cases h2 : x.pv
    · simp; omega
    · have hmv : x.muV = -1 := x.hpv h2
      simp [hmv]; omega
    · have hmu : x.muU = -1 := x.hpu h1
      simp [hmu]; omega
    · have hmu : x.muU = -1 := x.hpu h1
      have hmv : x.muV = -1 := x.hpv h2
      simp [hmu, hmv]; omega

/-! ### 3. |A| + |D| ≤ B Strictly Stronger Than One-Sided F = A + D ≤ B -/

theorem abs_sum_implies_F_le_B (A D B : Int)
    (h : (Int.natAbs A : Int) + (Int.natAbs D : Int) ≤ B) :
    A + D ≤ B := by
  omega

theorem abs_sum_strictly_stronger_than_F (B : Int) (hB : 0 ≤ B) :
    ∃ A D : Int, A + D = 0 ∧ A + D ≤ B ∧ B < (Int.natAbs A : Int) + (Int.natAbs D : Int) := by
  refine ⟨B + 1, -(B + 1), by omega, by omega, ?_⟩
  omega

end MicaRatio38

#print axioms MicaRatio38.gapwise_A_plus_D_eq_F
#print axioms MicaRatio38.prime_conditioned_neighbor_identity
#print axioms MicaRatio38.abs_sum_implies_F_le_B
#print axioms MicaRatio38.abs_sum_strictly_stronger_than_F
