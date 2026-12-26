import Split253
open MeasureTheory Filter Topology Complex
noncomputable section
def invTwoPi253 : ℂ := (2 * (Real.pi : ℂ))⁻¹
theorem bridge253 (r : Fin 158 → ℂ) (γ : Fin 158 → ℝ) (H : ℂ → ℂ)
    (hc : ContinuousOn H rect253)
    (poles : ∀ z : ℂ, 0 < z.re → z.re ≤ 1/4 → |z.im| ≤ 120 →
      lap253 z = H z + ∑ k, r k / (z - (γ k : ℂ)*I))
    (ab : ∀ Y, Tendsto (fun s => invTwoPi253 * spec253 Y s lap253) damp253 (𝓝 (conv253 Y)))
    (ap : ∀ Y g, Tendsto (fun s => invTwoPi253 * spec253 Y s (resolvent253 g)) damp253 (𝓝 (poleConv253 g Y)))
    (Y : ℝ) : conv253 Y = invTwoPi253 * remainder253 H Y +
      ∑ k, r k * poleConv253 (γ k) Y := by
  have h := ((boundary253 H hc Y).const_mul invTwoPi253).add
    (tendsto_finsetSum Finset.univ (fun k _ => (ap Y (γ k)).const_mul (r k)))
  apply tendsto_nhds_unique (ab Y)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [specSplit253 r γ H hc poles Y s hs,mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring
#print axioms bridge253
