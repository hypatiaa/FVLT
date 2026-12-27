import Tail46
open Finset
namespace Crowd46
-- Counts by physical block and by (gap, residue, vertical window).
theorem crowd (B C : Finset ℕ) (n m : ℕ → ℤ) (P T R H : ℤ)
    (pop : ∑ i ∈ B, n i = P)
    (pairs : ∑ i ∈ B, (n i)^2 = P+2*T)
    (place : ∑ j ∈ C, m j = T)
    (rect : ∑ j ∈ C, (m j)^2 = T+R)
    (many : (B.card:ℤ)*(P+2*H) < P^2)
    (big : (C.card:ℤ) ≤ H) :
    H^2 ≤ (C.card:ℤ)*(H+R) := by
  have a : (∑ i ∈ B, n i)^2 ≤ (B.card:ℤ)*∑ i ∈ B, (n i)^2 := by
    simpa using (sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℤ)) n)
  have b : (∑ j ∈ C, m j)^2 ≤ (C.card:ℤ)*∑ j ∈ C, (m j)^2 := by
    simpa using (sum_mul_sq_le_sq_mul_sq C (fun _ => (1:ℤ)) m)
  rw [pop,pairs] at a
  rw [place,rect] at b
  have h : H ≤ T := by
    by_contra! e
    exact many.not_ge (a.trans (mul_le_mul_of_nonneg_left (by omega) (by positivity)))
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ T+H-(C.card:ℤ) by omega)]

theorem exceeds (L K c R : ℤ) (hl : 0 < L) (hk : 0 ≤ K)
    (k2 : L ≤ K^2) (ks : 2*K < L) (hc : 0 ≤ c) (cc : c ≤ L^4)
    (h : (2*K*L^4)^2 ≤ c*(2*K*L^4 + R)) : 2*L^5 < R := by
  by_contra! bad
  have a : c*(2*K*L^4 + R) ≤ L^4*(2*K*L^4 + 2*L^5) :=
    (mul_le_mul_of_nonneg_left (add_le_add_right bad _) hc).trans
      (mul_le_mul_of_nonneg_right cc (by positivity))
  nlinarith [mul_le_mul_of_nonneg_right k2 (show 0 ≤ L^8 by positivity),
    mul_lt_mul_of_pos_right ks (show 0 < L^8 by positivity)]
#print axioms crowd
#print axioms exceeds
end Crowd46
