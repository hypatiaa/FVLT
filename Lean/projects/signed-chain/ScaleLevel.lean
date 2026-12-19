import ScaleTree
noncomputable section
namespace SignedCut.Scales
open RHConnections.ArithmeticFourierInversion

def pairTerm (x h : ℕ) := 2 * inc (S 1) x h * inc (S 1) (x+h) h
def alignedCost (x h count : ℕ) :=
  ∑ t ∈ Finset.range count, |pairTerm (x+t*(h+h)) h|

theorem whole_level (x h count : ℕ) :
    alignedCost x h count ≤
      4 * ∑ i ∈ Finset.range (count*(h+h)), |inc (S 1) (x+i) h| := by
  induction count with
  | zero => simp [alignedCost]
  | succ n ih =>
    unfold alignedCost at *
    rw [Finset.sum_range_succ,Nat.succ_mul,Finset.sum_range_add,mul_add (4:ℝ)]
    simp_rw [← Nat.add_assoc x (n*(h+h))]
    exact add_le_add ih (sibling _ _)

theorem level_with_exceptions (x h count : ℕ) (e : Finset ℕ) (d : ℝ)
    (hd : 0 ≤ d)
    (good : ∀ i < count*(h+h), i ∉ e → |inc (S 1) (x+i) h| ≤ d*h) :
    alignedCost x h count ≤
      4*((count*(h+h):ℕ)*(d*h) + (e.card:ℝ)*h) := by
  apply (whole_level x h count).trans
  let u := Finset.range (count*(h+h))
  have bound (i : ℕ) (hi : i ∈ u) :
      |inc (S 1) (x+i) h| ≤ d*h + if i ∈ e then (h:ℝ) else 0 := by
    by_cases he : i ∈ e
    · rw [ite_eq_left he]
      have a := RHConnections.ArithmeticFourierShortBlocks.scalar_S_lipschitz 1 (x+i) (x+i+h) (by omega)
      apply le_add_of_nonneg_of_le (by positivity)
      simpa [inc] using a
    · rw [ite_eq_right he,add_zero]
      exact good i (Finset.mem_range.mp hi) he
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
  apply (Finset.sum_le_sum bound).trans
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,show u.card = count*(h+h) by simp [u]]
  have sub : u.filter (· ∈ e) ⊆ e := fun _ hi => (Finset.mem_filter.mp hi).2
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card sub)
    (Nat.cast_nonneg _))

def squares (x h count : ℕ) :=
  ∑ i ∈ Finset.range count, (inc (S 1) (x+i*h) h)^2

theorem signed_step (x h count : ℕ) :
    squares x (h+h) count = squares x h (count+count) +
      ∑ i ∈ Finset.range count, pairTerm (x+i*(h+h)) h := by
  induction count with
  | zero => simp [squares]
  | succ n ih =>
    unfold squares at *
    rw [show n.succ+n.succ=n+n+1+1 by omega,Finset.sum_range_succ,
      Finset.sum_range_succ _ (n+n+1),Finset.sum_range_succ _ (n+n),Finset.sum_range_succ _ n,
      ih,Nat.succ_mul,Nat.add_mul,← Nat.mul_add,← Nat.add_assoc x]
    unfold pairTerm inc
    simp only [Nat.add_assoc]
    ring

end SignedCut.Scales
