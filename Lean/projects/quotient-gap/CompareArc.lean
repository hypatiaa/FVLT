import ScaleArc

open Set MeasureTheory Filter Asymptotics CellArc ScaleArc TileMean
noncomputable section
namespace CompareArc

def rim (n h : ℕ) : Set ℝ :=
  Icc ((n:ℝ)-h) n ∪ Icc (4*(n:ℝ)-h) (4*n)

theorem rimCost (n h : ℕ) :
    volume (rim n h) ≠ ⊤ ∧ volume.real (rim n h) ≤ 2*h := by
  unfold rim
  constructor
  · exact measure_union_ne_top (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])
  · apply (measureReal_union_le _ _).trans
    rw [Real.volume_real_Icc,Real.volume_real_Icc]
    simp only [sub_sub_cancel,max_eq_left (Nat.cast_nonneg _)]
    linarith

theorem interior (n h r : ℕ) (s : ℝ) (hs : 0 ≤ s) (he : s ∉ rim n h) :
    clip n h r s = 0 ∨ clip n h r s = ap h r s := by
  have a := Nat.floor_le hs
  unfold rim at he
  simp only [Set.mem_union,Set.mem_Icc,not_or] at he
  by_cases p : s < n
  · left
    have u : s < (n:ℝ)-h := lt_of_not_ge fun w => he.1 ⟨w,p.le⟩
    have v : ⌊s⌋₊+h < n := by exact_mod_cast (show (⌊s⌋₊:ℝ)+h < n by linarith)
    apply Finset.sum_eq_zero
    intro j hj
    have := Finset.mem_range.mp hj
    rw [ite_eq_right (by omega)]
  have lo : n ≤ ⌊s⌋₊ := Nat.le_floor (le_of_not_gt p)
  by_cases q : 4*(n:ℝ) < s
  · left
    have v : 4*n ≤ ⌊s⌋₊ := Nat.le_floor (by exact_mod_cast q.le)
    apply Finset.sum_eq_zero
    intro j hj
    rw [ite_eq_right (by omega)]
  right
  have u : s < 4*(n:ℝ)-h := lt_of_not_ge fun w => he.2 ⟨w,le_of_not_gt q⟩
  have v : ⌊s⌋₊+h < 4*n := by exact_mod_cast (show (⌊s⌋₊:ℝ)+h < 4*n by linarith)
  rw [BlockArc.actual]
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  rw [ite_eq_left (by omega)]

def refSum (h H r : ℕ) (s : ℝ) := (h:ℝ)/H * ap H r s
def residual (h H r : ℕ) (s : ℝ) := ap h r s - refSum h H r s
def energy (h H : ℕ) (s : ℝ) := (residual h H 1 s)^2 + (residual h H 5 s)^2

theorem measurableEnergy (h H : ℕ) : Measurable (energy h H) := by
  have m (k r : ℕ) : Measurable (ap k r) := by
    simp_rw [funext (BlockArc.actual r k)]
    exact (measurable_of_countable (fun t : ℕ => BlockArc.run (BlockArc.weight r) t k)).comp
      measurable_id.nat_floor
  unfold energy residual refSum
  fun_prop

theorem pack (I : Set ℝ) (hi : MeasurableSet I) (fi : volume I ≠ ⊤)
    (F : ℝ → ℝ) (mf : Measurable F) (int : IntegrableOn F I)
    (nn : ∀ s, 0 ≤ F s) (A B : ℝ) (ha : 0 ≤ A) :
    ∃ E : Set ℝ, volume E ≠ ⊤ ∧ volume.real E * B ≤ A * (∫ s in I, F s) ∧
      ∀ s ∈ I, s ∉ E → A * F s ≤ B := by
  let E := I ∩ {s | B < A * F s}
  have sub : E ⊆ I := inter_subset_left
  have me : MeasurableSet E := hi.inter (measurableSet_lt measurable_const (measurable_const.mul mf))
  have ef := ne_top_of_le_ne_top fi (measure_mono sub)
  refine ⟨E,ef,?_,fun s hs he => le_of_not_gt fun t => he ⟨hs,t⟩⟩
  have : IsFiniteMeasure (volume.restrict I) := ⟨by simpa using fi.lt_top⟩
  have bi : IntegrableOn (E.indicator fun _ => B) I := (integrable_const B).indicator me
  have z : (∫ s in I, E.indicator (fun _ => B) s) ≤ ∫ s in I, A * F s := by
    apply setIntegral_mono_on bi (int.const_mul A) hi
    intro s _
    by_cases p : s ∈ E
    · rw [indicator_of_mem p]
      exact le_of_lt p.2
    · rw [indicator_of_notMem p]
      exact mul_nonneg ha (nn s)
  rw [integral_indicator me,setIntegral_const,measureReal_restrict_apply me,
    inter_eq_self_of_subset_left sub,integral_const_mul] at z
  simpa using z

theorem recover (h H r : ℕ) (s L : ℝ) (hl : 0 ≤ L) (hr : r = 1 ∨ r = 5)
    (a : 4*L^2 * energy h H s ≤ (h:ℝ)^2)
    (b : 2*L*|refSum h H r s| ≤ h) :
    L*|ap h r s| ≤ h := by
  have m : (residual h H r s)^2 ≤ energy h H s := by
    unfold energy
    rcases hr with rfl|rfl
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have u : (2*L*|residual h H r s|)^2 ≤ (h:ℝ)^2 := by
    rw [mul_pow, sq_abs]
    nlinarith [mul_le_mul_of_nonneg_left m (sq_nonneg L)]
  have v : 2*L*|residual h H r s| ≤ h := by
    nlinarith [Nat.cast_nonneg (α := ℝ) h]
  have w := abs_add_le (residual h H r s) (refSum h H r s)
  unfold residual at w v
  rw [sub_add_cancel] at w
  linarith [mul_le_mul_of_nonneg_left w hl]

theorem one (n h H : ℕ) (X C : ℝ) (hx : 0 < X) (hp : 0 < h)
    (edge : (Real.log X)^40*h ≤ X)
    (int : IntegrableOn (energy h H) (Icc X (2*X)))
    (cmp : (Real.log X)^120 * (∫ s in Icc X (2*X), energy h H s) ≤ C*X*(h:ℝ)^2)
    (long : ∀ s ∈ Icc X (2*X), ∀ r : ℕ, r = 1 ∨ r = 5 →
      2*(Real.log X)^40 * |refSum h H r s| ≤ h) :
    OneScale n h (4*C+2) X := by
  let L := (Real.log X)^40
  have hl : 0 ≤ L := by unfold L; positivity
  obtain ⟨E,ef,c,g⟩ := pack (Icc X (2*X)) measurableSet_Icc (by simp [Real.volume_Icc])
    (energy h H) (measurableEnergy h H) int (fun s => by unfold energy; positivity)
    (4*L^2) ((h:ℝ)^2) (by positivity)
  obtain ⟨rf,rc⟩ := rimCost n h
  refine ⟨E ∪ rim n h,measure_union_ne_top ef rf,?_,?_⟩
  · have u : L * volume.real E ≤ 4*C*X := by
      apply le_of_mul_le_mul_right _ (show 0 < (h:ℝ)^2 by positivity)
      have t := mul_le_mul_of_nonneg_left c hl
      rw [show (Real.log X)^120 = L^3 by unfold L; ring] at cmp
      linarith
    change L * _ ≤ _
    apply (mul_le_mul_of_nonneg_left (measureReal_union_le _ _) hl).trans
    change L*h ≤ X at edge
    linarith [mul_le_mul_of_nonneg_left rc hl]
  · intro s hs he r hr
    rcases interior n h r s (hx.le.trans hs.1) (fun w => he (Or.inr w)) with z|z
    · simp [z]
    rw [z]
    exact recover h H r s L hl hr (g s hs fun w => he (Or.inl w)) (long s hs r hr)

def CompareAt (h : ℕ) (C X : ℝ) : Prop :=
  0 < X ∧ (Real.log X)^40*h ≤ X ∧ ∃ H : ℕ, h < H ∧
    (Real.log X)^120 * (∫ s in Icc X (2*X), energy h H s) ≤ C*X*(h:ℝ)^2 ∧
    ∀ s ∈ Icc X (2*X), ∀ r : ℕ, r = 1 ∨ r = 5 →
      2*(Real.log X)^40 * |refSum h H r s| ≤ h

theorem integrableEnergy (h H : ℕ) (X : ℝ) :
    IntegrableOn (energy h H) (Icc X (2*X)) := by
  have : IsFiniteMeasure (volume.restrict (Icc X (2*X))) := by infer_instance
  let M := (h:ℝ) + |(h:ℝ)/H| * H
  apply (integrable_const (M^2+M^2)).mono' (measurableEnergy h H).aestronglyMeasurable
  apply Eventually.of_forall
  intro s
  have u (r : ℕ) : |residual h H r s| ≤ M := by
    refine (abs_sub _ _).trans ?_
    unfold refSum M
    rw [abs_mul]
    exact add_le_add (trivialAP h r s)
      (mul_le_mul_of_nonneg_left (trivialAP H r s) (abs_nonneg _))
  have v (r : ℕ) : (residual h H r s)^2 ≤ M^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (u r) 2
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold energy; positivity)]
  exact add_le_add (v 1) (v 5)

theorem localStep (n h : ℕ) (C X : ℝ) (hp : 0 < h) (a : CompareAt h C X) :
    OneScale n h (4*C+2) X := by
  obtain ⟨hx,hedge,H,_,cmp,long⟩ := a
  exact one n h H X C hx hp hedge (integrableEnergy h H X) cmp long

def Comparison : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∃ b h : ℕ, 0 < b ∧ b ≤ n ∧
    4*b*(Real.log n)^8 ≤ Real.sqrt n ∧ 0 < h ∧ 2*h ≤ n ∧ 4*h*(Real.log n)^16 ≤ b ∧
    CompareAt h C ((n:ℝ)/2) ∧ CompareAt h C n ∧ CompareAt h C (2*n)

theorem scales (a : Comparison) : ThreeScales := by
  obtain ⟨C,hc,ht⟩ := a
  refine ⟨4*C+2,by positivity,?_⟩
  filter_upwards [ht] with n hn
  obtain ⟨b,h,hb,bn,bs,hh,h2,hs,l,m,r⟩ := hn
  exact ⟨b,h,hb,bn,bs,hh,h2,hs,localStep n h C _ hh l,localStep n h C _ hh m,
    localStep n h C _ hh r⟩

theorem crossing (a : Comparison) :
    TileMean.avg =O[atTop] (fun n : ℕ => (n:ℝ)/(Real.log n)^4) := by
  exact ScaleArc.crossing (scales a)

open BlockArc

def tooth (d r t : ℕ) : ℝ :=
  if (t+1)%6 = r ∧ d ∣ t+1 then 1 else 0

theorem repeatTooth (d r t : ℕ) : tooth d r (t+6*d) = tooth d r t := by
  unfold tooth
  rw [show t+6*d+1 = t+1+6*d by omega,Nat.add_mul_mod_self_left]
  have eq : d ∣ t+1+6*d ↔ d ∣ t+1 := (Nat.dvd_add_iff_left (dvd_mul_left d 6)).symm
  simp only [eq]

theorem oneHit (d r t j : ℕ) (hj : j ≤ d) : run (tooth d r) t j ≤ 1 := by
  classical
  let B := (Finset.range j).filter (fun i => (t+i+1)%6 = r ∧ d ∣ t+i+1)
  have c : B.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    have u : ∀ i ∈ B, ∀ k ∈ B, i ≤ k → i = k := by
      intro i hi k hk h
      obtain ⟨_,_,a⟩ := Finset.mem_filter.mp hi
      obtain ⟨l,_,b⟩ := Finset.mem_filter.mp hk
      have p := Finset.mem_range.mp l
      have e : d ∣ k-i := by
        rw [show k-i = t+k+1-(t+i+1) by omega]
        exact Nat.dvd_sub b a
      by_contra ne
      have := Nat.le_of_dvd (by omega : 0 < k-i) e
      omega
    intro i hi k hk
    rcases le_total i k with h|h
    · exact u i hi k hk h
    · exact (u k hk i hi h).symm
  unfold run tooth
  rw [← Finset.sum_filter]
  change (∑ _i ∈ B, (1:ℝ)) ≤ 1
  simpa using (show (B.card:ℝ) ≤ 1 by exact_mod_cast c)

theorem blocks (d r t j k : ℕ) (hj : j ≤ k*d) : run (tooth d r) t j ≤ k := by
  induction k generalizing t j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [this,run]
  | succ k ih =>
    by_cases h : j ≤ d
    · exact (oneHit d r t j h).trans (by simp)
    rw [Nat.succ_mul] at hj
    have v := ih (t+d) (j-d) (by omega)
    have a := oneHit d r t d le_rfl
    rw [show j = d + (j-d) by omega]
    unfold run at *
    rw [Finset.sum_range_add]
    simp only [← Nat.add_assoc,Nat.cast_succ]
    linarith

theorem slideTooth (d r t h j : ℕ) :
    run (tooth d r) t h - run (tooth d r) (t+j) h =
    run (tooth d r) t j - run (tooth d r) (t+h) j := by
  have a := Finset.sum_range_add (fun x => tooth d r (t+x)) h j
  have b := Finset.sum_range_add (fun x => tooth d r (t+x)) j h
  rw [Nat.add_comm j h] at b
  simp only [← Nat.add_assoc] at a b
  unfold run
  linarith

theorem periodicRun (d r t j : ℕ) :
    run (tooth d r) (t+j) (6*d) = run (tooth d r) t (6*d) := by
  have e : run (tooth d r) (t+6*d) j = run (tooth d r) t j := by
    apply Finset.sum_congr rfl
    intro i _
    rw [show t+6*d+i = t+i+6*d by omega,repeatTooth]
  linarith [slideTooth d r t (6*d) j]

theorem centered (d r t h : ℕ) :
    |((6*d:ℕ):ℝ)*run (tooth d r) t h - h*run (tooth d r) t (6*d)| ≤
      ((6*d:ℕ):ℝ)*6 := by
  have nn (x j : ℕ) : 0 ≤ run (tooth d r) x j := by
    apply Finset.sum_nonneg
    intro i _
    unfold tooth
    split <;> norm_num
  have eq : (h:ℝ)*run (tooth d r) t (6*d) =
      ∑ j ∈ Finset.range (6*d), run (tooth d r) (t+j) h := by
    rw [BlockArc.swap]
    simp [periodicRun]
  rw [eq,show ((6*d:ℕ):ℝ)*run (tooth d r) t h =
       ∑ _j ∈ Finset.range (6*d), run (tooth d r) t h by simp, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j ∈ Finset.range (6*d), (6:ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [slideTooth]
      have a := blocks d r t j 6 (Finset.mem_range.mp hj).le
      have b := blocks d r (t+h) j 6 (Finset.mem_range.mp hj).le
      norm_num at a b
      exact abs_le.mpr ⟨by linarith [nn t j],by linarith [nn (t+h) j]⟩
    _ = _ := by simp

theorem constantTypeI (d r t h H : ℕ) (hd : 0 < d) (hh : h ≤ H) (hp : 0 < H) :
    |run (tooth d r) t h - (h:ℝ)/H * run (tooth d r) t H| ≤ 12 := by
  let P : ℝ := ((6*d:ℕ):ℝ)
  have pp : 0 < P := by unfold P; positivity
  have hp' : (0:ℝ) < H := by exact_mod_cast hp
  have u : (h:ℝ) ≤ H := by exact_mod_cast hh
  have a := abs_le.mp (centered d r t h)
  have b := abs_le.mp (centered d r t H)
  apply abs_le.mpr
  constructor <;> apply le_of_mul_le_mul_left _ (mul_pos pp hp') <;>
    unfold P <;> field_simp <;>
    nlinarith [mul_le_mul_of_nonneg_left a.1 hp'.le,mul_le_mul_of_nonneg_left a.2 hp'.le,
      mul_le_mul_of_nonneg_left b.1 (Nat.cast_nonneg (α := ℝ) h),
      mul_le_mul_of_nonneg_left b.2 (Nat.cast_nonneg (α := ℝ) h),
      mul_le_mul_of_nonneg_left u pp.le]

theorem signedTypeI (S : Finset ℕ) (a : ℕ → ℝ) (r t h H : ℕ)
    (hs : ∀ d ∈ S, 0 < d) (hh : h ≤ H) (hp : 0 < H) :
    |∑ d ∈ S, a d * (run (tooth d r) t h - (h:ℝ)/H * run (tooth d r) t H)| ≤
      12 * ∑ d ∈ S, |a d| := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  rw [abs_mul,mul_comm 12]
  exact mul_le_mul_of_nonneg_left (constantTypeI d r t h H (hs d hd) hh hp) (abs_nonneg _)

def piece (S : Finset ℕ) (a : ℕ → ℝ) (r t h H : ℕ) :=
  ∑ d ∈ S, a d * (run (tooth d r) t h - (h:ℝ)/H * run (tooth d r) t H)

def rest (S : Finset ℕ) (a : ℕ → ℝ) (h H r : ℕ) (s : ℝ) :=
  residual h H r s - piece S a r ⌊s⌋₊ h H

theorem remainder (S : Finset ℕ) (a : ℕ → ℝ) (h H : ℕ) (s : ℝ)
    (hs : ∀ d ∈ S, 0 < d) (hh : h ≤ H) (hp : 0 < H) :
    energy h H s ≤ 2*((rest S a h H 1 s)^2 + (rest S a h H 5 s)^2) +
      576*(∑ d ∈ S, |a d|)^2 := by
  have p (r : ℕ) : (residual h H r s)^2 ≤ 2*(rest S a h H r s)^2 +
      288*(∑ d ∈ S, |a d|)^2 := by
    have b : |piece S a r ⌊s⌋₊ h H| ≤ 12 * ∑ d ∈ S, |a d| :=
      signedTypeI S a r _ h H hs hh hp
    have u := pow_le_pow_left₀ (abs_nonneg _) b 2
    rw [sq_abs] at u
    unfold rest
    nlinarith [sq_nonneg (residual h H r s - 2*piece S a r ⌊s⌋₊ h H)]
  unfold energy
  linarith [p 1,p 5]
end CompareArc

#print axioms CompareArc.rimCost
#print axioms CompareArc.interior
#print axioms CompareArc.measurableEnergy
#print axioms CompareArc.pack
#print axioms CompareArc.recover
#print axioms CompareArc.one
#print axioms CompareArc.integrableEnergy
#print axioms CompareArc.localStep
#print axioms CompareArc.scales
#print axioms CompareArc.crossing
#print axioms CompareArc.repeatTooth
#print axioms CompareArc.oneHit
#print axioms CompareArc.blocks
#print axioms CompareArc.slideTooth
#print axioms CompareArc.periodicRun
#print axioms CompareArc.centered
#print axioms CompareArc.constantTypeI
#print axioms CompareArc.signedTypeI
#print axioms CompareArc.remainder
