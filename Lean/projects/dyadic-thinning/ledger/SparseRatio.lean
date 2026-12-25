import SparseCount
open Finset
namespace SparseCount
theorem cap (L : ℕ) :
    5*(sieve.map (fun p => L/p+1)).sum ≤ 4*L+55 := by
  simp only [sieve,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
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
  linarith only [h5, h7, h11, h13, h17, h19, h23, h29, h31, h37, h41]
theorem density (h : ℕ) (large : 12000 ≤ h) :
    h ≤ 64 * (clean h (h/12-1) sieve).card := by
  have b := unionBound h (h/12-1) sieve (by decide)
  have c := cap (h/12-1)
  omega
theorem ratio (h U M : ℕ) (large : 12000 ≤ h) (size : U ≤ h)
    (R : Finset ℕ) (count : U = R.card + 2*M)
    (eligible : ∀ b, h < 2*b → b ≤ h → b%6 = 1 → (∀ p ∈ sieve, ¬ p ∣ b) →
      b ∈ R ∨ ∃ k : ℕ, 0 < k ∧ k*b ≤ h ∧ k*b ≠ b) :
    128*M ≤ 63*U ∧ U < R.card*R.card := by
  have sub : (clean h (h/12-1) sieve).card ≤ R.card := by
    apply card_le_card_of_injOn (val h)
    · intro j hj
      obtain ⟨a,b⟩ := mem_filter.mp hj
      have t := mem_range.mp a
      have x : h < 2*val h j := by unfold val;omega
      have y : val h j ≤ h := by unfold val;omega
      rcases eligible _ x y (by unfold val;omega) b with ok|⟨k,hk,hi,ne⟩
      · exact ok
      by_cases e : k = 1
      · simp [e] at ne
      have := Nat.mul_le_mul_right (val h j) (show 2 ≤ k by omega)
      omega
    · intro j _ k _ e
      unfold val at e
      omega
  have := density h large
  constructor
  · omega
  · have t : 64 < R.card := by omega
    nlinarith
#print axioms density
#print axioms ratio
end SparseCount
