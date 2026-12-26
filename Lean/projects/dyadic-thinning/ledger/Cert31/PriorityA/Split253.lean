import Boundary253
open MeasureTheory Filter Topology Complex
noncomputable section
def resolvent253 (g : ℝ) (z : ℂ) := (z - ↑g * I)⁻¹
def causal253 (g u : ℝ) := if 0 ≤ u then osc253 g u else 0
theorem lapCausal253 (g : ℝ) (z : ℂ) (hz : 0 < z.re) :
    (∫ u : ℝ, exp (-z * ↑u) * causal253 g u) = resolvent253 g z := by
  have he : (fun u : ℝ => exp (-z * ↑u) * causal253 g u) =
      (Set.Ici (0:ℝ)).indicator (fun u => exp ((-(z - ↑g*I)) * ↑u)) := by
    funext u
    by_cases hu : 0 ≤ u
    · simp only [Set.indicator_of_mem (Set.mem_Ici.mpr hu), causal253, ite_eq_left hu,
        osc253, ← exp_add]
      congr 1
      push_cast
      ring
    · simp [Set.indicator,hu,causal253]
  rw [he, integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
    integral_exp_mul_complex_Ioi (by simpa using hz)]
  simp only [resolvent253, ofReal_zero, mul_zero, exp_zero, neg_div_neg_eq, one_div]
theorem specSplit253 (r : Fin 158 → ℂ) (γ : Fin 158 → ℝ) (H : ℂ → ℂ)
    (hc : ContinuousOn H rect253)
    (poles : ∀ z : ℂ, 0 < z.re → z.re ≤ 1/4 → |z.im| ≤ 120 →
      lap253 z = H z + ∑ k, r k / (z - (γ k : ℂ)*I))
    (Y s : ℝ) (hs : s ∈ Set.Ioc (0:ℝ) (1/4)) :
    spec253 Y s lap253 = spec253 Y s H + ∑ k, r k * spec253 Y s (resolvent253 (γ k)) := by
  have h1 : IntegrableOn (fun t => wt253 Y t * H (↑s + ↑t*I)) seg253 :=
    ((wtCont253 Y).mul (hc.comp (by fun_prop : ContinuousOn (fun t : ℝ => (↑s + ↑t*I : ℂ)) seg253)
      (fun _ h => inRect253 ⟨hs.1.le,hs.2⟩ h))).integrableOn_Icc
  let f := fun k t => r k * (wt253 Y t * resolvent253 (γ k) (↑s + ↑t*I))
  have hi : ∀ k ∈ Finset.univ, IntegrableOn (f k) seg253 := by
    intro k _
    apply ContinuousOn.integrableOn_Icc
    apply continuousOn_const.mul
    apply (wtCont253 Y).mul
    apply ContinuousOn.inv₀
    · fun_prop
    · intro t _ h
      have := congrArg Complex.re h
      simp at this
      exact hs.1.ne' this
  unfold spec253
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ hi, ← integral_add h1 (integrable_finsetSum _ hi)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have h := inRect253 (s := s) ⟨hs.1.le,hs.2⟩ ht
  dsimp only
  rw [poles _ (by simpa using hs.1) h.2.1 h.2.2, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  unfold f resolvent253
  rw [div_eq_mul_inv]; ring
#print axioms specSplit253
