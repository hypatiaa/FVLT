import Crowd46
open Finset Crowd46
namespace Cross46
-- n counts prime endpoints per block, m counts prime pairs per cell.
-- Count the necessary compensation without using a signed-energy hypothesis as input to the counts.
theorem obstruction (B C : Finset ℕ) (n m : ℕ → ℤ) (L K : ℤ)
    (hl : 0 < L) (hk : 0 ≤ K) (k2 : L ≤ K^2) (ks : 2*K < L)
    (cells : (C.card:ℤ) ≤ L^4)
    (place : ∑ i ∈ B, n i * (n i - 1) = 2 * ∑ j ∈ C, m j)
    (many : (B.card:ℤ)*((∑ i ∈ B, n i)+2*(2*K*L^4)) < (∑ i ∈ B, n i)^2) :
    2*L^5 < ∑ j ∈ C, m j*(m j-1) := by
  have expand : ∀ (S : Finset ℕ) (f : ℕ → ℤ),
      (∑ i ∈ S, (f i)^2) = (∑ i ∈ S, f i) + ∑ i ∈ S, f i*(f i-1) := by
    intro S f
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have hh : (C.card:ℤ) ≤ 2*K*L^4 := cells.trans
    (le_mul_of_one_le_left (by positivity) (by nlinarith))
  apply exceeds L K _ _ hl hk k2 ks (by positivity) cells
  exact crowd B C n m _ _ _ _ rfl (by rw [expand B,place]) rfl (expand C m) many hh
#print axioms obstruction
end Cross46
