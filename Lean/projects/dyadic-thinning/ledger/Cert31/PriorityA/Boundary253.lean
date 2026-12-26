import Assembly253
open MeasureTheory Filter Topology Complex
noncomputable section
def rect253 := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1/4 ∧ |z.im| ≤ 120}
def seg253 := Set.Icc (-120 : ℝ) 120
abbrev damp253 := 𝓝[Set.Ioc (0:ℝ) (1/4)] 0
instance : NeBot damp253 := by
  unfold damp253
  rw [nhdsWithin_Ioc_eq_nhdsGT (by norm_num : (0:ℝ) < 1/4)]
  infer_instance
def wt253 (Y t : ℝ) := osc253 Y t * (win253 (t/120) : ℂ)
def spec253 (Y s : ℝ) (F : ℂ → ℂ) :=
  ∫ t in seg253, wt253 Y t * F (↑s + ↑t * I)

theorem wtCont253 (Y : ℝ) : ContinuousOn (wt253 Y) seg253 := by
  have he : Set.EqOn (wt253 Y) (fun t : ℝ => osc253 Y t *
      (↑((1-|t/120|)*Real.cos (Real.pi*(t/120)) +
      Real.sin (Real.pi*|t/120|)/Real.pi) : ℂ)) seg253 := by
    intro t ht
    have ht' : -120 ≤ t ∧ t ≤ 120 := ht
    simp only [wt253,win253,ite_eq_left (show |t/120| ≤ 1 by rw [abs_le]; constructor <;> linarith)]
  exact ContinuousOn.congr (by unfold osc253; fun_prop) he

theorem inRect253 {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) (1/4)) (ht : t ∈ seg253) :
    (↑s + ↑t * I : ℂ) ∈ rect253 := by
  simpa [rect253,abs_le] using And.intro hs.1 (And.intro hs.2 (show -120 ≤ t ∧ t ≤ 120 from ht))

set_option maxHeartbeats 900000 in
theorem boundary253 (H : ℂ → ℂ) (hc : ContinuousOn H rect253) (Y : ℝ) :
    Tendsto (fun s => spec253 Y s H) damp253 (𝓝 (remainder253 H Y)) := by
  let f := fun s t : ℝ => wt253 Y t * H (↑s + ↑t*I)
  have hf : ContinuousOn (Function.uncurry f) ((Set.Icc (0:ℝ) (1/4)) ×ˢ seg253) := by
    exact ((wtCont253 Y).comp continuous_snd.continuousOn (fun _ h => h.2)).mul
      (hc.comp (by fun_prop : ContinuousOn (fun p : ℝ × ℝ => (↑p.1 + ↑p.2 * I : ℂ)) _)
        (fun _ h => inRect253 h.1 h.2))
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf
  have hz : (∫ t in seg253, f 0 t) = remainder253 H Y := by
    simp only [f,wt253,osc253,seg253,remainder253,ofReal_zero,zero_add,mul_assoc,mul_comm Y]
  rw [← hz]
  have he : ∀ᶠ s in damp253, s ∈ Set.Icc (0:ℝ) (1/4) :=
    mem_of_superset self_mem_nhdsWithin Set.Ioc_subset_Icc_self
  have ht : ∀ᵐ t ∂volume.restrict seg253, t ∈ seg253 := ae_restrict_mem measurableSet_Icc
  unfold spec253
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_ ?_ ?_
  · filter_upwards [he] with s hs
    exact ((wtCont253 Y).mul (hc.comp (by fun_prop : ContinuousOn (fun t : ℝ => (↑s + ↑t*I : ℂ)) _)
      (fun _ h => inRect253 hs h))).aestronglyMeasurable measurableSet_Icc
  · filter_upwards [he] with s hs
    filter_upwards [ht] with t h
    exact hC (s,t) ⟨hs,h⟩
  · unfold seg253
    exact integrable_const C
  · filter_upwards [ht] with t h
    have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) (1/4) := by norm_num [Set.mem_Icc]
    have hct : ContinuousOn (fun s => f s t) (Set.Icc (0:ℝ) (1/4)) :=
      continuousOn_const.mul (hc.comp (by fun_prop : ContinuousOn (fun s : ℝ => (↑s + ↑t*I : ℂ)) (Set.Icc (0:ℝ) (1/4))) (fun _ hs => inRect253 hs h))
    exact (hct 0 h0).mono Set.Ioc_subset_Icc_self
#print axioms boundary253
