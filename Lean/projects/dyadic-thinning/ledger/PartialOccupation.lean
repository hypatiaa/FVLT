import SignLimits
open Finset
namespace PartialOccupation
theorem cofactor {r : ℕ} (large : 1 < r) (small : r < 42^2)
    (sieved : ∀ p : ℕ, p.Prime → p ≤ 41 → ¬ p ∣ r) : r.Prime := by
  by_contra h
  have le := Nat.minFac_sq_le_self (by omega) h
  have bound : r.minFac ≤ 41 := by nlinarith
  exact sieved _ (Nat.minFac_prime (by omega)) bound (Nat.minFac_dvd _)
theorem flip (k : ℕ) : (-1:ℤ)^(k+1) = -((-1:ℤ)^k) := by rw [pow_succ];ring
variable {I : Type}
def F (s : Finset I) (occ : I → ℕ) (z : ℤ) := ∑ i ∈ s, z ^ occ i
theorem histogram (s : Finset I) (occ : I → ℕ) (K : Finset ℕ)
    (cover : ∀ i ∈ s, occ i ∈ K) :
    F s occ (-1) = ∑ k ∈ K, ((s.filter fun i => occ i = k).card:ℤ)*(-1)^k := by
  unfold F
  rw [← sum_fiberwise_of_maps_to cover]
  apply sum_congr rfl
  intro k _
  calc
    _ = ∑ _i ∈ s.filter (fun i => occ i = k), (-1:ℤ)^k :=
      sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ = _ := by simp
theorem error (s : Finset I) (m a u : I → ℤ)
    (h : ∀ i ∈ s, |m i - a i| ≤ u i) :
    |(∑ i ∈ s, m i) - ∑ i ∈ s, a i| ≤ ∑ i ∈ s, u i := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)
theorem certify (M S U : ℤ) (e : |M-S| ≤ U) :
    (U < S → 0 < M) ∧ (S < -U → M < 0) := by
  rw [abs_le] at e; omega
def mode (j : ℕ) := (-1:ℤ)^j
theorem period (j : ℕ) : mode (j+30) = mode j := by
  unfold mode; rw [pow_add];norm_num
theorem shifted (j : ℕ) : mode (j+1) = -mode j := flip j
theorem evenCells (a b : ℤ) : (a+b)+(a-b)=2*a := by ring
theorem unresolved : (1:ℤ) ≠ -1 ∧ |(1:ℤ)-0| ≤ 1 ∧ |(-1:ℤ)-0| ≤ 1 := by decide
#print axioms cofactor
#print axioms flip
#print axioms histogram
#print axioms error
#print axioms certify
#print axioms period
#print axioms shifted
#print axioms evenCells
#print axioms unresolved
end PartialOccupation
