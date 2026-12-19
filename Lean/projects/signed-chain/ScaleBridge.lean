import ChainContrast
noncomputable section
namespace SignedCut.Scales.Sieve.Gram
open SignedCut.Scales.Dilation

theorem improvement (n : ℕ) (a m u v : ℕ → ℝ) (s r : ℝ)
    (hr : r * energy n v = dot n (diff (diff a m s) u 1) v) :
    cost n a m (fun i => u i + r*v i) s + r^2 * energy n v = cost n a m u s := by
  rw [ledger,ledger,add_assoc,add_right_inj]
  let z := diff (diff a m s) u 1
  suffices energy n (diff z v r) = energy n z - 2*r*dot n z v + r^2*energy n v by
    rw [show diff (diff a m s) (fun i => u i + r*v i) 1 = diff z v r by
      funext i; simp [z,diff]; ring]
    change energy n (diff z v r) + r^2 * energy n v = energy n z
    change r * energy n v = dot n z v at hr
    rw [this, ← hr]
    ring
  unfold energy diff dot
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem adjacent (x h n : ℕ) (hx : 0 < x) (s c d : ℝ) (hs : 0 < s) :
    (∑ t ∈ Finset.range n, A 2 x h t * A 2 x h (t+1)) ≤
      cost n (A 2 x h) (model x h) (trend x h c d) s / (2*s) +
      (B 2 x h 0)^2 - (B 2 x h n)^2 -
      (∑ t ∈ Finset.range n, (A 2 x h t)^2)/8 + n*(2*((h:ℝ)/x)^2) := by
  have H := (chain_interval x h n s c d 0 0 hs).2
  unfold dot at H
  exact (scale_bound x h n hx).trans (by gcongr)

end SignedCut.Scales.Sieve.Gram
