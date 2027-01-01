import Mathlib
open Finset
namespace PrimeDepth

theorem small (p k : ℕ) (hp : p.Prime) (h : 5 ≤ p) (hk : 0 < k)
    (lt : k < 8) (he : 2 ∣ k) : ¬ p ∣ k := by
  intro d
  have a := Nat.le_of_dvd hk d
  have b : k = 6 := by omega
  rw [b] at d
  rcases hp.dvd_mul.mp (show p ∣ 2*3 from d) with u | u
  · have := Nat.le_of_dvd (by decide : 0 < 2) u
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) u
    omega

theorem large (p k L : ℕ) (hk : 0 < k) (gap : p*k < L) (big : L ≤ p*p) :
    ¬ p ∣ k := by
  intro d
  exact (not_lt_of_ge (Nat.mul_le_mul_left p (Nat.le_of_dvd hk d))) (gap.trans_le big)

theorem depth (p q k : ℕ) (hp : p.Prime) (d : p ∣ q)
    (sq : ¬p^2 ∣ q) (hk : ¬p ∣ k) : p ∣ q*k ∧ ¬p^2 ∣ q*k := by
  refine ⟨dvd_mul_of_dvd_left d _, ?_⟩
  obtain ⟨u, rfl⟩ := d
  rw [pow_two, mul_assoc]
  intro h
  have x : p ∣ u*k := Nat.dvd_of_mul_dvd_mul_left hp.pos h
  have y := (hp.dvd_mul.mp x).resolve_right hk
  exact sq (by rw [pow_two]; exact mul_dvd_mul_left p y)

theorem energy (p D P E : ℝ) (h : (p-1)*E=(p-1)*D-(P-D)) :
    P = p*D-(p-1)*E := by linarith

theorem contrast (p D P E : ℝ) (h : P = p*D-(p-1)*E) :
    (P < D ↔ 0 < (p-1)*(E-D)) ∧ (P = D ↔ (p-1)*(E-D) = 0) := by
  constructor <;> constructor <;> intro a <;> linarith
end PrimeDepth
#print axioms PrimeDepth.small
#print axioms PrimeDepth.large
#print axioms PrimeDepth.depth
#print axioms PrimeDepth.energy
#print axioms PrimeDepth.contrast
