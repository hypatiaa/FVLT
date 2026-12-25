import SparseCount
open Finset
open SparseCount
namespace ExchangeCount
def sieve83 : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83]
theorem cap (L : ℕ) :
    20*(sieve83.map (fun p => L/p+1)).sum ≤ 19*L+21*20 := by
  simp only [sieve83,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  have h5 := Nat.div_mul_le_self L 5
  have h7 := Nat.div_mul_le_self L 7
  have h11 := Nat.div_mul_le_self L 11
  have h13 := Nat.div_mul_le_self L 13
  have h17 := Nat.div_mul_le_self L 17
  have h19 := Nat.div_mul_le_self L 19
  have h23 := Nat.div_mul_le_self L 23
  have h29 := Nat.div_mul_le_self L 29
  have h31 := Nat.div_mul_le_self L 31
  have h37 := Nat.div_mul_le_self L 37
  have h41 := Nat.div_mul_le_self L 41
  have h43 := Nat.div_mul_le_self L 43
  have h47 := Nat.div_mul_le_self L 47
  have h53 := Nat.div_mul_le_self L 53
  have h59 := Nat.div_mul_le_self L 59
  have h61 := Nat.div_mul_le_self L 61
  have h67 := Nat.div_mul_le_self L 67
  have h71 := Nat.div_mul_le_self L 71
  have h73 := Nat.div_mul_le_self L 73
  have h79 := Nat.div_mul_le_self L 79
  have h83 := Nat.div_mul_le_self L 83
  linarith only [h5, h7, h11, h13, h17, h19, h23, h29, h31, h37, h41, h43, h47, h53, h59, h61, h67, h71, h73, h79, h83]
theorem density (h : ℕ) (large : 100000 ≤ h) :
    h ≤ 300 * (clean h (h/12-1) sieve83).card := by
  have b := unionBound h (h/12-1) sieve83 (by decide)
  have c := cap (h/12-1)
  omega
theorem ratio (h U M : ℕ) (large : 100000 ≤ h) (size : U ≤ h)
    (R : Finset ℕ) (count : U = R.card + 2*M)
    (eligible : ∀ b, h < 2*b → b ≤ h → b%6 = 1 → (∀ p ∈ sieve83, ¬ p ∣ b) →
      b ∈ R ∨ ∃ k : ℕ, 0 < k ∧ k*b ≤ h ∧ k*b ≠ b) :
    600*M ≤ 299*U ∧ U < R.card*R.card := by
  have sub : (clean h (h/12-1) sieve83).card ≤ R.card := by
    apply card_le_card_of_injOn (val h)
    · intro j hj
      obtain ⟨a,b⟩ := mem_filter.mp hj
      have t := mem_range.mp a
      have x : h < 2*val h j := by unfold SparseCount.val;omega
      have y : val h j ≤ h := by unfold SparseCount.val;omega
      rcases eligible _ x y (by unfold SparseCount.val;omega) b with ok|⟨k,hk,hi,ne⟩
      · exact ok
      by_cases e : k = 1
      · simp [e] at ne
      have := Nat.mul_le_mul_right (val h j) (show 2 ≤ k by omega)
      omega
    · intro j _ k _ e
      unfold SparseCount.val at e
      omega
  have := density h large
  constructor
  · omega
  · have t : 300 < R.card := by omega
    nlinarith
#print axioms density
#print axioms ratio
end ExchangeCount
