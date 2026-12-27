import Mathlib
open Finset Filter Topology
namespace PrimeLock
set_option maxHeartbeats 1000000

def primeSign (P : Finset ℕ) (n : ℕ) : ℤ :=
  ∏ p ∈ P, if p ∣ n then (-1:ℤ) else 1

theorem locked (P : Finset ℕ) {n h : ℕ} (hd : ∀ p ∈ P, p ∣ h) :
    primeSign P n * primeSign P (n+h) = 1 := by
  unfold primeSign
  rw [← prod_mul_distrib]
  refine prod_eq_one fun p hp => ?_
  have iff : p ∣ n+h ↔ p ∣ n := by simp [Nat.dvd_iff_mod_eq_zero,Nat.add_mod, Nat.mod_eq_zero_of_dvd (hd p hp)]
  simp only [iff]
  split <;> decide

theorem step (P : Finset ℕ) (p n m : ℕ) (hp : p ∉ P) :
    primeSign (insert p P) n * primeSign (insert p P) m =
      if (p ∣ n ↔ p ∣ m) then primeSign P n * primeSign P m else -(primeSign P n * primeSign P m) := by
  unfold primeSign
  rw [prod_insert hp, prod_insert hp]
  by_cases a : p ∣ n <;> by_cases b : p ∣ m <;> simp [a,b]

def mass (s : ℕ → Finset ℕ) (w : ℕ → ℤ) (h : ℕ) :=
  ∑ n ∈ s h, w n * w (n+h)

theorem overload (P : Finset ℕ) (s : ℕ → Finset ℕ) (T : Finset ℕ)
    (hd : ∀ h ∈ T, ∀ p ∈ P, p ∣ h) (G Y N : ℕ)
    (cap : ∀ h ∈ T, (s h).card ≤ N)
    (many : T.card * Y + G * (G * N) < G * ∑ h ∈ T, (s h).card) :
    G < (T.filter fun h => (Y:ℤ) < G * mass s (primeSign P) h).card := by
  let E := T.filter fun h => (Y:ℤ) < G * mass s (primeSign P) h
  change G < E.card
  by_contra! no
  have term (h : ℕ) (hh : h ∈ T) :
      G * (s h).card ≤ Y + (if h ∈ E then G*N else 0) := by
    split
    · exact le_trans (Nat.mul_le_mul_left G (cap h hh)) (by omega)
    · rename_i he
      have v : mass s (primeSign P) h = (s h).card := by
        simp [mass,locked P (hd := hd h hh)]
      simp [E,hh,v] at he
      exact_mod_cast he
  have z := sum_le_sum term
  rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    show T.filter (fun h => h ∈ E) = E from filter_mem_eq_inter |>.trans
      (inter_eq_right.mpr (filter_subset _ _))] at z
  exact many.not_ge (le_trans z (Nat.add_le_add_left (Nat.mul_le_mul_right _ no) _))

theorem normalizedLimit (q : ℕ → ℝ) (c : ℝ) (hq : Tendsto q atTop (𝓝 c))
    (cost : ℕ → ℝ) (hc : Tendsto cost atTop (𝓝 0))
    (bound : ∀ᶠ n in atTop, -cost n ≤ q n) : 0 ≤ c := by
  simpa using le_of_tendsto_of_tendsto hc.neg hq bound

theorem repeatedTest (q C : ℝ) (h : ∀ n : ℕ, 1 ≤ n →
    -(C * (1 + (n:ℝ))) ≤ (n:ℝ)^2 * q) : 0 ≤ q := by
  by_contra! neg
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*|C|+1)/(-q) + 1)
  have a := div_pos (show 0 < 2*|C|+1 by positivity) (neg_pos.mpr neg)
  have b : (1:ℝ) < n := by linarith
  have d := (div_lt_iff₀ (neg_pos.mpr neg)).mp
    (show (2*|C|+1)/(-q) < n by linarith)
  have e := h n (by exact_mod_cast b.le)
  nlinarith [mul_lt_mul_of_pos_right d (show (0:ℝ) < n by linarith),
    mul_le_mul_of_nonneg_right (le_abs_self C) (show (0:ℝ) ≤ 1+n by positivity),
    mul_nonneg (abs_nonneg C) (sub_nonneg.mpr b.le)]

#print axioms locked
#print axioms step
#print axioms overload
#print axioms normalizedLimit
#print axioms repeatedTest
end PrimeLock
