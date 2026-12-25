import Cubic30
namespace Obstruction30
-- A real-valued energy bound plus an asymptotic approximation along returning phases.
theorem transfer (q b : ℝ) (W : ℕ → ℝ)
    (returns : ∀ e : ℝ, 0 < e → ∀ N : ℕ, ∃ n ≥ N, q ≤ W n + e)
    (gap : b < q) : ∀ N : ℕ, ∃ n ≥ N, b < W n := by
  intro N
  obtain ⟨n,h,k⟩ := returns ((q-b)/2) (by linarith) N
  exact ⟨n,h,by linarith⟩
theorem rectangle (a b : ℝ) (ha : 0.72197148 ≤ a) (hb : 0.08379788 ≤ b) :
    1.0565297 < 2*(a^2+b^2) := by
  have p : (0.72197148:ℝ)^2 ≤ a^2 := by gcongr
  have r : (0.08379788:ℝ)^2 ≤ b^2 := by gcongr
  linarith
theorem violates (a b : ℝ) (ha : 0.72197148 ≤ a) (hb : 0.08379788 ≤ b)
    (Q : ℕ → ℝ)
    (returns : ∀ e : ℝ, 0 < e → ∀ N : ℕ, ∃ n ≥ N, 2*(a^2+b^2) ≤ Q n + e) :
    ∀ N : ℕ, ∃ n ≥ N, 1.0565297 < Q n :=
  transfer _ _ Q returns (rectangle a b ha hb)
#print axioms transfer
#print axioms rectangle
#print axioms violates
end Obstruction30
