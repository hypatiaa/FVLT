import TileMean

open Set MeasureTheory Filter Asymptotics TileMean
noncomputable section
namespace BlockArc

def weight (r t : ℕ) : ℝ :=
  if (t+1)%6 = r then (ArithmeticFunction.moebius (t+1) : ℝ) else 0
def run (f : ℕ → ℝ) (t k : ℕ) := ∑ j ∈ Finset.range k, f (t+j)
def mass (b t : ℕ) := |run (weight 1) t b| + |run (weight 5) t b|
def total (n b : ℕ) := run (mass b) n (2*n+1)
def bad (n H b : ℕ) := (Finset.Icc n (2*n)).filter fun i =>
  (H:ℝ)*b/(2*(Real.log n)^8) < run (mass b) i H
def cell (n i : ℕ) := Icc (n:ℝ) (2*n) ∩ Ico (i:ℝ) (i+1)

theorem actual (r k : ℕ) (z : ℝ) :
    ap k r z = run (weight r) ⌊z⌋₊ k := by
  unfold ap
  rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range]
  rw [show ⌊z⌋₊+k+1-(⌊z⌋₊+1) = k by omega]
  unfold run weight
  exact Finset.sum_congr rfl fun j _ => by rw [show ⌊z⌋₊+1+j = ⌊z⌋₊+j+1 by omega]

theorem edge (r t k : ℕ) : |run (weight r) t k| ≤ k := by
  simpa only [actual, Nat.floor_natCast] using trivialAP k r (t:ℝ)

theorem swap (f : ℕ → ℝ) (t k b : ℕ) :
    (∑ j ∈ Finset.range b, run f (t+j) k) =
    ∑ i ∈ Finset.range k, run f (t+i) b := by
  unfold run
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg f (by omega)

theorem slide (r t k j : ℕ) :
    run (weight r) t k - run (weight r) (t+j) k =
    run (weight r) t j - run (weight r) (t+k) j := by
  have a := Finset.sum_range_add (fun x => weight r (t+x)) k j
  have b := Finset.sum_range_add (fun x => weight r (t+x)) j k
  rw [Nat.add_comm j k] at b
  simp only [← Nat.add_assoc] at a b
  unfold run
  linarith

theorem smooth (r t k b : ℕ) :
    (b:ℝ)*|run (weight r) t k| ≤
    (∑ i ∈ Finset.range k, |run (weight r) (t+i) b|) + 2*(b:ℝ)^2 := by
  have q : |(b:ℝ)*run (weight r) t k - ∑ i ∈ Finset.range k, run (weight r) (t+i) b| ≤
      2*(b:ℝ)^2 := by
    rw [← swap, show (b:ℝ)*run (weight r) t k =
        ∑ _j ∈ Finset.range b, run (weight r) t k by simp, ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j ∈ Finset.range b, 2*(b:ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [slide]
        have le : (j:ℝ) ≤ b := by exact_mod_cast (Finset.mem_range.mp hj).le
        exact (abs_sub _ _).trans (by linarith [edge r t j,edge r (t+k) j])
      _ = _ := by simp; ring
  have a := abs_add_le (∑ i ∈ Finset.range k, run (weight r) (t+i) b)
    ((b:ℝ)*run (weight r) t k - ∑ i ∈ Finset.range k, run (weight r) (t+i) b)
  rw [add_sub_cancel, abs_mul, abs_of_nonneg (Nat.cast_nonneg b)] at a
  exact a.trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) q)

theorem contained (f : ℕ → ℝ) (pos : ∀ x, 0 ≤ f x) (a k t H : ℕ)
    (l : t ≤ a) (u : a+k ≤ t+H) : run f a k ≤ run f t H := by
  have eqn (x y : ℕ) : run f x y = ∑ i ∈ Finset.Ico x (x+y), f i := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    rfl
  rw [eqn,eqn]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => pos i)
  exact fun i hi => by simp only [Finset.mem_Ico] at *; omega

theorem maxBound (b r t H a k : ℕ) (hr : r = 1 ∨ r = 5)
    (l : t ≤ a) (u : a+k ≤ t+H) :
    (b:ℝ)*|run (weight r) a k| ≤ run (mass b) t H + 2*(b:ℝ)^2 := by
  apply (smooth r a k b).trans
  apply add_le_add_left
  refine le_trans ?_ (contained (mass b) (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
    a k t H l u)
  apply Finset.sum_le_sum
  intro i _
  rcases hr with rfl|rfl
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_add_of_nonneg_left (abs_nonneg _)

theorem count (n H b : ℕ) (h : H ≤ n) :
    ((bad n H b).card:ℝ) * ((H:ℝ)*b/(2*(Real.log n)^8)) ≤ H * total n b := by
  let g := mass b
  have pos (x) : 0 ≤ g x := add_nonneg (abs_nonneg _) (abs_nonneg _)
  calc
    _ = ∑ _i ∈ bad n H b, (H:ℝ)*b/(2*(Real.log n)^8) := by simp
    _ ≤ ∑ i ∈ bad n H b, run g i H := Finset.sum_le_sum fun _ hi =>
      (Finset.mem_filter.mp hi).2.le
    _ ≤ run (fun i => run g i H) n (n+1) := by
      have e := Finset.sum_Ico_eq_sum_range (fun i => run g i H) n (n+(n+1))
      rw [Nat.add_sub_cancel_left] at e
      unfold run at *
      rw [← e]
      apply Finset.sum_le_sum_of_subset_of_nonneg _
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => pos _)
      intro i hi
      have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1)
      rw [Finset.mem_Ico]
      omega
    _ = ∑ j ∈ Finset.range H, run g (n+j) (n+1) := swap g n H (n+1)
    _ ≤ ∑ _j ∈ Finset.range H, total n b := by
      apply Finset.sum_le_sum
      intro j hj
      have a := Finset.mem_range.mp hj
      exact contained g pos _ _ n (2*n+1) (by omega) (by omega)
    _ = _ := by simp

def FixedMean : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∃ b : ℕ, 0 < b ∧
    4*b*(Real.log n)^8 ≤ Real.sqrt n ∧
    total n b ≤ C*n*b/(Real.log n)^16

theorem cells (n H b : ℕ) :
    volume.real (⋃ i ∈ bad n H b, cell n i) ≤ (bad n H b).card := by
  apply (measureReal_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ bad n H b, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      apply (measureReal_mono (μ := volume) (s₂ := Ico (i:ℝ) (i+1))
        inter_subset_right (by simp [Real.volume_Ico])).trans
      simp [Real.volume_real_Ico]
    _ = _ := by simp

theorem price (n H b : ℕ) (C : ℝ) (hn : 1 < n) (hh : n ≤ H^2) (hu : H ≤ n)
    (hb : 0 < b) (h : total n b ≤ C*n*b/(Real.log n)^16) :
    ((bad n H b).card:ℝ) ≤ (2*C)*n/(Real.log n)^8 := by
  have p : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have ph : 0 < H := Nat.pos_of_ne_zero (by intro he; rw [he] at hh; norm_num at hh; omega)
  have d : 0 < (H:ℝ)*b/(2*(Real.log n)^8) := by positivity
  apply le_of_mul_le_mul_right _ d
  refine (count n H b hu).trans ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg H)).trans ?_)
  exact le_of_eq (by field_simp)

theorem goodStart (n H b : ℕ) (hn : 1 < n) (hb : 0 < b)
    (limit : 4*b*(Real.log n)^8 ≤ (H:ℝ)) (s : ℝ) (hs : s ∈ Icc (n:ℝ) (2*n))
    (out : s ∉ ⋃ i ∈ bad n H b, cell n i)
    (z : ℝ) (k : ℕ) (hz : s ≤ z) (hk : z+k ≤ s+H)
    (r : ℕ) (hr : r = 1 ∨ r = 5) :
    |ap k r z| ≤ (H:ℝ)/(Real.log n)^8 := by
  have ps : 0 ≤ s := (Nat.cast_nonneg n).trans hs.1
  have cap : run (mass b) ⌊s⌋₊ H ≤ (H:ℝ)*b/(2*(Real.log n)^8) := by
    by_contra! high
    apply out
    have a : ⌊s⌋₊ ≤ 2*n := by
      have q := Nat.floor_mono hs.2
      rw [show 2*(n:ℝ) = ↑(2*n:ℕ) by push_cast; rfl, Nat.floor_natCast] at q
      exact q
    have m : ⌊s⌋₊ ∈ bad n H b := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.le_floor hs.1,a⟩,high⟩
    exact mem_iUnion.mpr ⟨⌊s⌋₊,mem_iUnion.mpr ⟨m,hs,Nat.floor_le ps,Nat.lt_floor_add_one s⟩⟩
  have endpt := Nat.floor_mono hk
  rw [window z k (ps.trans hz),window s H ps] at endpt
  have l := maxBound b r _ _ _ _ hr (Nat.floor_mono hz) endpt
  have p : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have q : 2*(b:ℝ)^2 ≤ (H:ℝ)*b/(2*(Real.log n)^8) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right limit (Nat.cast_nonneg b)]
  rw [actual]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < b by positivity)
  refine l.trans ((add_le_add cap q).trans ?_)
  exact le_of_eq (by field_simp; ring)

theorem major (h : FixedMean) : MajorArc := by
  obtain ⟨C,hC,event⟩ := h
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [event,eventually_gt_atTop 1] with n hyp hn
  obtain ⟨b,hb,l,t⟩ := hyp
  intro H hh hu
  have m (i : ℕ) : MeasurableSet (cell n i) := measurableSet_Icc.inter measurableSet_Ico
  refine ⟨⋃ i ∈ bad n H b, cell n i, MeasurableSet.biUnion (Finset.countable_toSet _) (fun i _ => m i),
    ?_, (cells n H b).trans (price n H b C hn hh hu hb t),?_⟩
  · exact iUnion_subset fun _ => iUnion_subset fun _ => inter_subset_left
  · have v : Real.sqrt n ≤ (H:ℝ) := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by positivity, by exact_mod_cast hh⟩
    exact goodStart n H b hn hb (l.trans v)

theorem mean (h : FixedMean) :
    avg =O[atTop] (fun n : ℕ => (n:ℝ)/(Real.log n)^4) := by
  exact fromMajorArc (major h)

end BlockArc

#print axioms BlockArc.actual
#print axioms BlockArc.edge
#print axioms BlockArc.swap
#print axioms BlockArc.slide
#print axioms BlockArc.smooth
#print axioms BlockArc.contained
#print axioms BlockArc.maxBound
#print axioms BlockArc.count
#print axioms BlockArc.cells
#print axioms BlockArc.price
#print axioms BlockArc.goodStart
#print axioms BlockArc.major
#print axioms BlockArc.mean
