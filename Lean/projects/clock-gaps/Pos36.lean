import Init

namespace MicaPos36

/-! ### 1. Unconditional Cauchy-Schwarz Lower Bound on Aggregated Prime Pairs in Blocks -/

def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

def sumSqList : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSqList xs

def sumPairsDoubled : List Int → Int
  | [] => 0
  | x :: xs => x * (x - 1) + sumPairsDoubled xs

theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hna : 0 ≤ -a := by omega
    have heq : (-a) * (-a) = a * a := by simp [Int.neg_mul, Int.mul_neg]
    rw [← heq]
    exact Int.mul_nonneg hna hna

theorem sumSqList_nonneg : ∀ xs : List Int, 0 ≤ sumSqList xs
  | [] => by simp [sumSqList]
  | x :: xs => by
    have h1 : 0 ≤ x * x := sq_nonneg x
    have h2 : 0 ≤ sumSqList xs := sumSqList_nonneg xs
    simp only [sumSqList]
    omega

theorem cs_step (n x S Q : Int) (hn : 0 ≤ n) (hQ : 0 ≤ Q) (hcs : S * S ≤ n * Q) :
    (x + S) * (x + S) ≤ (n + 1) * (x * x + Q) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hsq : 0 ≤ S * S := sq_nonneg S
    have hzero : S * S = 0 := by omega
    have hS0 : S = 0 := by
      by_cases hSz : S = 0
      · exact hSz
      · exfalso; exact Int.mul_ne_zero hSz hSz hzero
    subst hS0
    have hlhs : (x + 0) * (x + 0) = x * x := by grind
    have hrhs : (0 + 1) * (x * x + Q) = x * x + Q := by grind
    omega
  · have hnpos : 0 < n := by omega
    have h1 : 0 ≤ (n * x - S) * (n * x - S) := sq_nonneg (n * x - S)
    have h2 : 0 ≤ (n + 1) * (n * Q - S * S) := Int.mul_nonneg (by omega) (by omega)
    have hdiff_mul : n * ((n + 1) * (x * x + Q) - (x + S) * (x + S))
        = (n * x - S) * (n * x - S) + (n + 1) * (n * Q - S * S) := by
      grind
    have hprod : 0 ≤ n * ((n + 1) * (x * x + Q) - (x + S) * (x + S)) := by omega
    by_cases hres : 0 ≤ (n + 1) * (x * x + Q) - (x + S) * (x + S)
    · omega
    · have hneg : n * ((n + 1) * (x * x + Q) - (x + S) * (x + S)) < 0 :=
        Int.mul_neg_of_pos_of_neg hnpos (by omega)
      omega

theorem cauchy_schwarz_blocks :
    ∀ ps : List Int, sumList ps * sumList ps ≤ (ps.length : Int) * sumSqList ps
  | [] => by simp [sumList, sumSqList]
  | x :: xs => by
    have ih := cauchy_schwarz_blocks xs
    have hQ := sumSqList_nonneg xs
    have hlen : ((x :: xs).length : Int) = (xs.length : Int) + 1 := by
      simp [List.length_cons]
    simp only [sumList, sumSqList, hlen]
    exact cs_step (xs.length : Int) x (sumList xs) (sumSqList xs) (Int.natCast_nonneg _) hQ ih

theorem sumPairsDoubled_eq :
    ∀ ps : List Int, sumPairsDoubled ps = sumSqList ps - sumList ps
  | [] => by simp [sumPairsDoubled, sumSqList, sumList]
  | x :: xs => by
    have ih := sumPairsDoubled_eq xs
    simp only [sumPairsDoubled, sumSqList, sumList]
    have hterm : x * (x - 1) = x * x - x := by grind
    omega

theorem aggregated_prime_pairs_lower_bound (ps : List Int) :
    sumList ps * sumList ps - (ps.length : Int) * sumList ps
      ≤ (ps.length : Int) * sumPairsDoubled ps := by
  have hcs := cauchy_schwarz_blocks ps
  have hpd := sumPairsDoubled_eq ps
  rw [hpd]
  have hmul : (ps.length : Int) * (sumSqList ps - sumList ps)
      = (ps.length : Int) * sumSqList ps - (ps.length : Int) * sumList ps := by
    grind
  omega

/-! ### 2. Contradiction Between Aggregated Prime Pairs and the G-Exemption Budget -/

theorem pp_exemption_budget_contradiction (ps : List Int) (B : Int)
    (hExceed : (ps.length : Int) * (2 * B) < sumList ps * sumList ps - (ps.length : Int) * sumList ps)
    (hBudget : sumPairsDoubled ps ≤ 2 * B) : False := by
  have hlb := aggregated_prime_pairs_lower_bound ps
  have hM : 0 ≤ (ps.length : Int) := Int.natCast_nonneg _
  have hmul : (ps.length : Int) * sumPairsDoubled ps ≤ (ps.length : Int) * (2 * B) :=
    Int.mul_le_mul_of_nonneg_left hBudget hM
  omega

/-! ### 3. Exact True Positive Pair Count Identity -/

theorem true_pos_count_identity (U F U_pos U_neg : Int)
    (hU : U = U_pos + U_neg) (hF : F = U_pos - U_neg) :
    2 * U_pos = U + F := by
  omega

end MicaPos36

#print axioms MicaPos36.cauchy_schwarz_blocks
#print axioms MicaPos36.aggregated_prime_pairs_lower_bound
#print axioms MicaPos36.pp_exemption_budget_contradiction
#print axioms MicaPos36.true_pos_count_identity
