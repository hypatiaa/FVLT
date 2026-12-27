import PrimeLock
open Finset
namespace PrimeLock
set_option maxHeartbeats 1000000

-- K tested gaps, N candidate starts per gap. Losses are upper bounds
-- for crossing a block, a square on either endpoint, or a common prime.
theorem sieveTransfer (P : Finset ℕ) (s : ℕ → Finset ℕ) (T : Finset ℕ)
    (hd : ∀ h ∈ T, ∀ p ∈ P, p ∣ h)
    (Y G N K boundary squares common : ℕ) (size : T.card = K)
    (cap : ∀ h ∈ T, (s h).card ≤ N)
    (cover : K*N ≤ (∑ h ∈ T, (s h).card) + boundary + squares + common)
    (hb : 8*boundary ≤ K*N) (hs : 32*squares ≤ 17*(K*N))
    (hc : 32*common ≤ 9*(K*N))
    (long : 64*G ≤ K) (wide : 64*Y ≤ G*N)
    (pos : 0 < Y) (gp : 0 < G) :
    G < (T.filter fun h => (Y:ℤ) < G * mass s (primeSign P) h).card := by
  apply overload P s T hd G Y N cap
  rw [size]
  have rem : K*N ≤ 16 * ∑ h ∈ T, (s h).card := by omega
  have kp : 0 < K := by omega
  have np : 0 < N := Nat.pos_of_mul_pos_left (show 0 < G*N by omega)
  have v := Nat.mul_le_mul_left G rem
  have w := Nat.mul_le_mul_left K wide
  have u := Nat.mul_le_mul_right (G*N) long
  have z : 0 < G*K*N := by positivity
  nlinarith only [v,w,u,z]

theorem inverseSquareBudget (n : ℕ) :
    (∑ i ∈ range n, 1 / ((i:ℝ)+5)^2) + 1 / ((n:ℝ)+4) ≤ 1/4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have e : 1 / ((n:ℝ)+5)^2 + 1 / ((n:ℝ)+1+4) ≤ 1 / ((n:ℝ)+4) := by
      field_simp
      linarith
    linarith

#print axioms sieveTransfer
#print axioms inverseSquareBudget
end PrimeLock
