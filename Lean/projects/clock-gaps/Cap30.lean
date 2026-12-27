import Init

namespace MicaCap30

/-! ### 1. Mixed.shape Holds for All-Positive Signs on Identical Support -/

theorem forced_diag_pos (a : Int) : a * (1 - a) ≤ 0 := by
  by_cases ha : a ≤ 0
  · exact Int.mul_nonpos_of_nonpos_of_nonneg ha (by omega)
  · exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)

theorem sq_nonneg_int (a : Int) : 0 ≤ a * a := by
  by_cases ha : 0 ≤ a
  · exact Int.mul_nonneg ha ha
  · have hna : 0 ≤ -a := by omega
    have h1 : (-a) * (-a) = a * a := by simp [Int.neg_mul, Int.mul_neg]
    rw [← h1]
    exact Int.mul_nonneg hna hna

theorem shape_holds_for_all_pos (i j : Int) :
    let a := -1 - 2 * i
    let b := -1 - 2 * j
    let cross1 := a * (1 - b) + (1 - a) * b
    (0 < a * b ∧ cross1 ≤ 0) ∨ (a * b < 0 ∧ 0 ≤ cross1) := by
  intro a b cross1
  have ha_ne : a ≠ 0 := by omega
  have hb_ne : b ≠ 0 := by omega
  have hab_ne : a * b ≠ 0 := Int.mul_ne_zero ha_ne hb_ne
  have h1 : a * a * (b * (1 - b)) ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos (sq_nonneg_int a) (forced_diag_pos b)
  have h2 : b * b * (a * (1 - a)) ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos (sq_nonneg_int b) (forced_diag_pos a)
  have hprod : a * b * cross1 = a * a * (b * (1 - b)) + b * b * (a * (1 - a)) := by
    dsimp [cross1]
    grind
  have hle : a * b * cross1 ≤ 0 := by omega
  by_cases hpos : 0 < a * b
  · left
    refine ⟨hpos, ?_⟩
    by_cases hc : cross1 ≤ 0
    · exact hc
    · have hm : 0 < a * b * cross1 := Int.mul_pos hpos (by omega)
      omega
  · right
    have hneg : a * b < 0 := by omega
    refine ⟨hneg, ?_⟩
    by_cases hc : 0 ≤ cross1
    · exact hc
    · have hm : 0 < (-(a * b)) * (-cross1) := Int.mul_pos (by omega) (by omega)
      have hnegneg : (-(a * b)) * (-cross1) = a * b * cross1 := by simp [Int.neg_mul, Int.mul_neg]
      omega

/-! ### 2. Dilation Obstruction Inside a Single Dyadic Interval [Y, 2Y) -/

theorem no_dilation_in_dyadic (Y a c m : Nat) (ha : Y ≤ a) (hc : c < 2 * Y) (hm : 2 ≤ m) :
    m * a ≠ c := by
  have h1 : 2 * Y ≤ 2 * a := Nat.mul_le_mul_left 2 ha
  have h2 : 2 * a ≤ m * a := Nat.mul_le_mul_right a hm
  omega

/-! ### 3. Stronger (G+1)-Sum Cap Implies Count Cap ≤ G -/

def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

theorem all_gt_implies_sum_gt (T : Int) :
    ∀ xs : List Int, xs ≠ [] → (∀ x ∈ xs, T < x) → (xs.length : Int) * T < sumList xs
  | [], hne, _ => absurd rfl hne
  | [x], _, hall => by
    have hx : T < x := hall x (by simp)
    simp [sumList]
    omega
  | x :: y :: rest, _, hall => by
    have hx : T < x := hall x (by simp)
    have hrest : ((y :: rest).length : Int) * T < sumList (y :: rest) :=
      all_gt_implies_sum_gt T (y :: rest) (by simp) (fun z hz => hall z (by simp [hz]))
    have hlen : ((x :: y :: rest).length : Int) * T = ((y :: rest).length : Int) * T + T := by
      simp only [List.length_cons]
      grind
    change ((x :: y :: rest).length : Int) * T < x + sumList (y :: rest)
    omega

/-! ### 4. Charging Shared Endpoints Once: Exact Block Sign-Entropy Identity -/

theorem block_pair_sum_via_sign_counts (np nm : Int) :
    (np - nm) * (np - nm) = (np + nm) * (np + nm) - 4 * (np * nm) := by
  grind

theorem overload_ge_net (P M : Int) :
    P + M ≤ max P 0 + max M 0 := by
  have hP : P ≤ max P 0 := by omega
  have hM : M ≤ max M 0 := by omega
  omega

end MicaCap30

#print axioms MicaCap30.shape_holds_for_all_pos
#print axioms MicaCap30.no_dilation_in_dyadic
#print axioms MicaCap30.all_gt_implies_sum_gt
#print axioms MicaCap30.block_pair_sum_via_sign_counts
#print axioms MicaCap30.overload_ge_net
