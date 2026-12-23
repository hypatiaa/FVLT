import Init
def total : List Int → Int
| [] => 0
| k :: ks => k + total ks
def work (n : Int) (ks : List Int) : Int := n + total ks
theorem work_le_budget_of_revisited (n B : Int) (ks : List Int)
    (h : total ks ≤ B - n) : work n ks ≤ B := by
  unfold work
  omega
theorem work_gt_budget_of_revisited (n B : Int) (ks : List Int)
    (h : B - n < total ks) : B < work n ks := by
  unfold work
  omega
theorem revisited_le_mul_length : ∀ (ks : List Int) (K : Int),
    (∀ k, k ∈ ks → k ≤ K) → total ks ≤ K * (ks.length : Int)
  | [], K, _ => by simp [total]
  | k :: ks, K, h => by
    have hk : k ≤ K := h k (by simp)
    have htail : ∀ j, j ∈ ks → j ≤ K := by
      intro j hj
      exact h j (by simp [hj])
    have ih := revisited_le_mul_length ks K htail
    simp only [total, List.length_cons, Int.natCast_add, Int.natCast_one,
      Int.mul_add, Int.mul_one]
    omega
theorem work_le_split_bound (n K : Int) (ks : List Int)
    (hK : ∀ k, k ∈ ks → k ≤ K) :
    work n ks ≤ n + K * (ks.length : Int) := by
  unfold work
  have h := revisited_le_mul_length ks K hK
  omega
theorem budget_needs_revisited_bound (n B : Int) (ks : List Int) :
    (work n ks ≤ B ↔ total ks ≤ B - n) := by
  unfold work
  omega
#print axioms work_le_split_bound
#print axioms budget_needs_revisited_bound
