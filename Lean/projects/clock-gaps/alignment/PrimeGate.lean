import Mathlib
open Finset Real
namespace PrimeGate

theorem oneSide (s : Finset ℕ) (r : ℕ → ℕ) (x : ℕ → ℝ)
    (z : ℝ) (hz : 1 ≤ z) (inj : Function.Injective r)
    (bounds : ∀ i ∈ s, z ≤ (r i : ℝ) ∧ (r i : ℝ) ≤ 2*z)
    (unit : ∀ i ∈ s, |x i| ≤ 1) :
    |∑ i ∈ s with (r i).Prime, x i| * log z ≤ log 4 * (2*z) := by
  let T := s.filter (fun i => (r i).Prime)
  have hsub : T.image r ⊆ (Icc 0 ⌊2*z⌋₊).filter Nat.Prime := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨hs,hp⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, Nat.le_floor (bounds i hs).2⟩,hp⟩
  calc
    _ ≤ (∑ i ∈ T, |x i|) * log z :=
      mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (log_nonneg hz)
    _ ≤ ∑ i ∈ T, log (r i : ℝ) := by
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      have h := (mem_filter.mp hi).1
      exact (mul_le_of_le_one_left (log_nonneg hz) (unit i h)).trans
        (Real.log_le_log (by linarith) (bounds i h).1)
    _ = ∑ n ∈ T.image r, log (n : ℝ) := by rw [sum_image inj.injOn]
    _ ≤ Chebyshev.theta (2*z) := by
      rw [Chebyshev.theta_eq_sum_Icc]
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro i hi _
      exact log_nonneg (by exact_mod_cast (mem_filter.mp hi).2.one_le)
    _ ≤ _ := Chebyshev.theta_le_log4_mul_x (by linarith)

theorem primeError (s : Finset ℕ) (t : ℕ) (m : ℕ → ℝ) (z : ℝ) (hz : 1 ≤ z)
    (band : ∀ u ∈ s, z ≤ (u : ℝ) ∧ ((u+t : ℕ) : ℝ) ≤ 2*z)
    (unit : ∀ u, |m u| ≤ 1) :
    |-(∑ u ∈ s with u.Prime, m (u+t)) - (∑ u ∈ s with (u+t).Prime, m u)| *
      log z ≤ 4 * log 4 * z := by
  have l := oneSide s id (fun u => m (u+t)) z hz Function.injective_id
    (fun u h => ⟨(band u h).1, (Nat.cast_le.mpr (Nat.le_add_right u t)).trans (band u h).2⟩)
    (fun u _ => unit _)
  have r := oneSide s (fun u => u+t) m z hz (fun _ _ e => Nat.add_right_cancel e)
    (fun u h => ⟨(band u h).1.trans (Nat.cast_le.mpr (Nat.le_add_right u t)),(band u h).2⟩)
    (fun u _ => unit _)
  simp only [id_eq] at l
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (log_nonneg hz)).trans ?_
  rw [abs_neg,add_mul]
  linarith
#print axioms oneSide
#print axioms primeError
end PrimeGate
