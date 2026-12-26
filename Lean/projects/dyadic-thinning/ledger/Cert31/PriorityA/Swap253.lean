import Bridge253
open MeasureTheory Filter Topology Complex
noncomputable section
def inv253 : Prop := ∀ y : ℝ, invTwoPi253 * (∫ t in seg253, wt253 y t) = ↑(kerFixed253 y)
def dampFn253 (s : ℝ) (b : ℝ → ℂ) (u : ℝ) := (↑(Real.exp (-s*u)) : ℂ) * b u
def lv253 (b : ℝ → ℂ) (z : ℂ) := ∫ u : ℝ, exp (-z * ↑u) * b u

theorem swap253 (b : ℝ → ℂ) (Y s : ℝ) (h : Integrable (dampFn253 s b)) (hi : inv253) :
    invTwoPi253 * spec253 Y s (lv253 b) =
    ∫ u : ℝ, (kerFixed253 (Y-u) : ℂ) * dampFn253 s b u := by
  let f := fun t u : ℝ => osc253 (-u) t * (wt253 Y t * dampFn253 s b u)
  have hw : IntegrableOn (wt253 Y) seg253 := (wtCont253 Y).integrableOn_Icc
  have hprod : Integrable (Function.uncurry f) ((volume.restrict seg253).prod volume) := by
    apply (hw.mul_prod h).bdd_mul (c := 1) (f := fun p : ℝ × ℝ => osc253 (-p.2) p.1)
    · unfold osc253; fun_prop
    · filter_upwards with p
      exact (norm_exp_ofReal_mul_I _).le
  have h1 : spec253 Y s (lv253 b) = ∫ t in seg253, ∫ u : ℝ, f t u := by
    unfold spec253 lv253
    apply integral_congr_ae
    filter_upwards with t
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    dsimp only [f,dampFn253,osc253]
    rw [ofReal_exp,show -(↑s+↑t*I)*(↑u : ℂ) = ↑(-u*t)*I + ↑(-s*u) by push_cast; ring,exp_add]
    ring
  rw [h1,integral_integral_swap hprod,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [← hi (Y-u),mul_assoc,← integral_mul_const]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  dsimp only [f,wt253,osc253]
  rw [show (↑((Y-u)*t) : ℂ)*I = ↑(-u*t)*I + ↑(Y*t)*I by push_cast; ring,exp_add]
  ring
#print axioms swap253
