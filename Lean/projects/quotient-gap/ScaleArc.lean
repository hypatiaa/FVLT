import CellArc

open Set MeasureTheory Filter Asymptotics CellArc
noncomputable section
namespace ScaleArc

def OneScale (n h : ℕ) (C X : ℝ) : Prop :=
  ∃ E : Set ℝ, volume E ≠ ⊤ ∧ (Real.log X)^40 * volume.real E ≤ C*X ∧
    ∀ s ∈ Icc X (2*X), s ∉ E → ∀ r : ℕ, r = 1 ∨ r = 5 →
      (Real.log X)^40 * |clip n h r s| ≤ h

theorem logHalf (n X : ℝ) (hn : 0 < n) (hl : 32 ≤ Real.log n) (hx : n/2 ≤ X) :
    Real.log n / 2 ≤ Real.log X := by
  have e := Real.log_le_log (by positivity : 0 < n/2) hx
  rw [Real.log_div hn.ne' (by norm_num)] at e
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem logCost (L T : ℝ) (hl : 32 ≤ L) (ht : L/2 ≤ T) :
    (L^16)^2 ≤ T^40 := by
  have a := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 32) hl 8
  have b : (2:ℝ)^40 ≤ L^8 := by norm_num at a ⊢; exact a
  calc
    _ = L^32 * (2:ℝ)^40 / 2^40 := by ring
    _ ≤ L^32 * L^8 / 2^40 := by gcongr
    _ = (L/2)^40 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by linarith) ht 40

theorem rescale (n h : ℕ) (C X : ℝ) (hn : 0 < (n:ℝ)) (hl : 32 ≤ Real.log n)
    (hx : (n:ℝ)/2 ≤ X) (a : OneScale n h C X) :
    ∃ E : Set ℝ, volume E ≠ ⊤ ∧ ((Real.log n)^16)^2 * volume.real E ≤ C*X ∧
      ∀ s ∈ Icc X (2*X), s ∉ E → ∀ r : ℕ, r = 1 ∨ r = 5 →
        (Real.log n)^16 * |clip n h r s| ≤ h := by
  obtain ⟨E,f,m,g⟩ := a
  have d := logCost _ _ hl (logHalf _ _ hn hl hx)
  refine ⟨E,f,(mul_le_mul_of_nonneg_right d measureReal_nonneg).trans m,?_⟩
  intro s hs he r hr
  have u : 1 ≤ (Real.log n)^16 := one_le_pow₀ (by linarith)
  have v : (Real.log n)^16 ≤ ((Real.log n)^16)^2 := by
    exact le_self_pow₀ u (by decide)
  exact (mul_le_mul_of_nonneg_right (v.trans d) (abs_nonneg _)).trans (g s hs he r hr)

theorem combine (n h : ℕ) (C : ℝ) (hc : 0 ≤ C) (hn : 0 < (n:ℝ))
    (hl : 32 ≤ Real.log n) (l : OneScale n h C ((n:ℝ)/2))
    (m : OneScale n h C n) (r : OneScale n h C (2*n)) :
    ∃ E : Set ℝ, volume E ≠ ⊤ ∧ ((Real.log n)^16)^2 * volume.real E ≤ C * (4*n) ∧
      outside n h ((Real.log n)^16) E := by
  obtain ⟨A,fa,ma,ga⟩ := rescale n h C _ hn hl le_rfl l
  obtain ⟨B,fb,mb,gb⟩ := rescale n h C _ hn hl (by linarith) m
  obtain ⟨F,ff,mf,gf⟩ := rescale n h C _ hn hl (by linarith) r
  refine ⟨(A ∪ B) ∪ F,measure_union_ne_top (measure_union_ne_top fa fb) ff,?_,?_⟩
  · have e := (measureReal_union_le (μ := volume) (A ∪ B) F).trans
      (add_le_add_left (measureReal_union_le A B) _)
    refine (mul_le_mul_of_nonneg_left e (sq_nonneg ((Real.log n)^16))).trans ?_
    rw [mul_add, mul_add]
    nlinarith [mul_nonneg hc hn.le]
  · intro s hs he
    rcases hs with ⟨lo,hi⟩
    by_cases a : s ≤ n
    · exact ga s ⟨lo,by linarith⟩ (fun e => he (Or.inl (Or.inl e)))
    by_cases b : s ≤ 2*n
    · exact gb s ⟨by linarith,b⟩ (fun e => he (Or.inl (Or.inr e)))
    exact gf s ⟨by linarith,by linarith⟩ (fun e => he (Or.inr e))

def ThreeScales : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∃ b h : ℕ, 0 < b ∧ b ≤ n ∧
    4*b*(Real.log n)^8 ≤ Real.sqrt n ∧ 0 < h ∧ 2*h ≤ n ∧ 4*h*(Real.log n)^16 ≤ b ∧
    OneScale n h C ((n:ℝ)/2) ∧ OneScale n h C n ∧ OneScale n h C (2*n)

theorem starts (a : ThreeScales) : RealStarts := by
  obtain ⟨C,hc,ht⟩ := a
  refine ⟨C,hc,?_⟩
  have t : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht,t.eventually (eventually_ge_atTop 32),eventually_gt_atTop 0] with n a hl hn
  obtain ⟨b,h,hb,bn,bs,hh,h2,hs,l,m,r⟩ := a
  exact ⟨b,h,hb,bn,bs,hh,h2,hs,combine n h C hc (by exact_mod_cast hn) hl l m r⟩

theorem crossing (a : ThreeScales) :
    TileMean.avg =O[atTop] (fun n : ℕ => (n:ℝ)/(Real.log n)^4) := by
  exact CellArc.crossing (starts a)

end ScaleArc

#print axioms ScaleArc.logHalf
#print axioms ScaleArc.logCost
#print axioms ScaleArc.rescale
#print axioms ScaleArc.combine
#print axioms ScaleArc.starts
#print axioms ScaleArc.crossing
