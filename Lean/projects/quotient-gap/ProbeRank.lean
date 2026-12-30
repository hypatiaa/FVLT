import PrimeTail

namespace ProbeRank

theorem contrast (u v c : ℝ) :
    (1+c)*u*v + c*u*(-v) + (1+c)*(-u)*v + (1+c)*(-u)*(-v) = u*v := by ring

theorem separate (u v c : ℝ) :
    c*u*v + c*u*(-v) + c*(-u)*v + c*(-u)*(-v) = 0 := by ring

theorem packet (k a : ℝ) :
    2*(k*a)*(k*a) = k/2*(4*k*a^2) := by ring

theorem spanScore {m : ℕ} (k : ℝ) (a : Fin m → ℝ) :
    ∑ i, 2*(k*a i)*(k*a i) = k/2*∑ i, 4*k*(a i)^2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => packet k (a i)

theorem blind {m r : ℕ} (L : (Fin m → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (h : r < m) :
    ∃ a, a ≠ 0 ∧ L a = 0 := by
  by_contra! hn
  have inj : Function.Injective L := by
    intro a b eq
    by_contra ne
    exact hn (a-b) (sub_ne_zero.mpr ne) (by rw [map_sub, eq, sub_self])
  have f := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_fin_fun] at f
  exact Nat.not_le.mpr h f

theorem price (E k C : ℝ) (he : 0 < E) (h : k/2*E ≤ C*E) : k/2 ≤ C := by
  exact (mul_le_mul_iff_left₀ he).mp h

theorem weighted (x y : ℝ) : 2*|x*y| ≤ x^2+y^2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|x|-|y|), sq_abs x, sq_abs y]

theorem restore (W R A D B : ℝ) (h : W = R+A)
    (ha : |A| ≤ D) (hr : |R| ≤ B) : |W| ≤ B+D := by
  exact PrimeTail.combine W R A B D h ha hr

end ProbeRank
#print axioms ProbeRank.contrast
#print axioms ProbeRank.separate
#print axioms ProbeRank.packet
#print axioms ProbeRank.spanScore
#print axioms ProbeRank.blind
#print axioms ProbeRank.price
#print axioms ProbeRank.weighted
#print axioms ProbeRank.restore
