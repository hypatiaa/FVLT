import ShortArc

open Set MeasureTheory Filter Asymptotics ExactDFT ShortArc BlockArc
noncomputable section
namespace CellArc

def clip (n h r : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range h, if n ≤ ⌊s⌋₊ + j ∧ ⌊s⌋₊ + j < 4*n then
    weight r (⌊s⌋₊ + j) else 0

def cellOf {N : ℕ} (x : ZMod N) := Ico (x.val:ℝ) (x.val+1)

theorem floorCell {N : ℕ} (x : ZMod N) (s : ℝ) (hs : s ∈ cellOf x) :
    ⌊s⌋₊ = x.val := by
  exact (Nat.floor_eq_iff (by exact le_trans (Nat.cast_nonneg _) hs.1)).mpr hs

theorem cyclic (n h r : ℕ) [NeZero (4*n)] (hh : h ≤ n)
    (x : ZMod (4*n)) (s : ℝ) (hs : s ∈ cellOf x) :
    box h (signal n r) x = (clip n h r s : ℂ) := by
  unfold box clip
  rw [floorCell x s hs, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have a := Finset.mem_range.mp hj
  have u := x.val_lt
  have t : (x+j).val = (x.val+j)%(4*n) := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  unfold signal
  rw [t]
  by_cases p : x.val+j < 4*n
  · by_cases a' : n ≤ x.val+j <;> simp [Nat.mod_eq_of_lt p,p,a']
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp [p,show ¬ n ≤ x.val+j-4*n by omega]

theorem early (n h r : ℕ) (hh : 2*h ≤ n) (s : ℝ) (hs : s < n/2) :
    clip n h r s = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have a := Finset.mem_range.mp hj
  have u : 2*⌊s⌋₊ ≤ n := by
    by_cases p : 0 ≤ s
    · have v : (2:ℝ)*⌊s⌋₊ ≤ n := by linarith [Nat.floor_le p]
      exact_mod_cast v
    · simp [Nat.floor_of_nonpos (le_of_not_ge p)]
  rw [ite_eq_right (by omega)]

theorem disjointCells {N : ℕ} [NeZero N] (x y : ZMod N) (ne : x ≠ y) :
    Disjoint (cellOf x) (cellOf y) := by
  apply Set.disjoint_left.mpr
  intro s sx sy
  apply ne
  have e := (floorCell x s sx).symm.trans (floorCell y s sy)
  simpa using congrArg (fun a : ℕ => (a : ZMod N)) e

theorem charge {N : ℕ} [NeZero N] (B : Finset (ZMod N)) (E : Set ℝ)
    (fin : volume E ≠ ⊤) (sub : ∀ x ∈ B, cellOf x ⊆ E) :
    (B.card:ℝ) ≤ volume.real E := by
  have a := measureReal_mono (μ := volume) (s₁ := ⋃ x ∈ B, cellOf x)
    (iUnion₂_subset sub) fin
  rw [measureReal_biUnion_finset (fun x _ y _ h => disjointCells x y h)
    (fun _ _ => measurableSet_Ico) (fun x hx => ne_top_of_le_ne_top fin (measure_mono (sub x hx)))] at a
  simpa [cellOf,Real.volume_real_Ico] using a

theorem ceiling (n h r : ℕ) [NeZero (4*n)] (x : ZMod (4*n)) :
    ‖box h (signal n r) x‖ ≤ (h:ℝ) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ Finset.range h, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      unfold signal
      split
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact DualBand.weightBound _ _
      · simp
    _ = _ := by simp

def outside (n h : ℕ) (D : ℝ) (E : Set ℝ) : Prop :=
  ∀ s ∈ Icc ((n:ℝ)/2) (4*n), s ∉ E → ∀ r : ℕ, r = 1 ∨ r = 5 →
    D * |clip n h r s| ≤ h

theorem common (n h : ℕ) [NeZero (4*n)] (hh : 2*h ≤ n)
    (D : ℝ) (E : Set ℝ) (fin : volume E ≠ ⊤) (good : outside n h D E) :
    ∃ B : Finset (ZMod (4*n)), (B.card:ℝ) ≤ volume.real E ∧
      ∀ x ∉ B, ∀ r : ℕ, r = 1 ∨ r = 5 → D * ‖box h (signal n r) x‖ ≤ h := by
  classical
  let B := Finset.univ.filter (fun x : ZMod (4*n) => cellOf x ⊆ E)
  refine ⟨B,charge B E fin (fun _ hx => (Finset.mem_filter.mp hx).2),?_⟩
  intro x hx r hr
  have a : ¬ cellOf x ⊆ E := fun he => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
  obtain ⟨s,hs,he⟩ := Set.not_subset.mp a
  rw [cyclic n h r (by omega) x s hs,Complex.norm_real,Real.norm_eq_abs]
  by_cases p : s < (n:ℝ)/2
  · simp [early n h r hh s p]
  have u : (x.val:ℝ)+1 ≤ 4*n := by exact_mod_cast x.val_lt
  exact good s ⟨le_of_not_gt p,hs.2.le.trans u⟩ he r hr

def RealStarts : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∃ b h : ℕ, 0 < b ∧ b ≤ n ∧
    4*b*(Real.log n)^8 ≤ Real.sqrt n ∧ 0 < h ∧ 2*h ≤ n ∧ 4*h*(Real.log n)^16 ≤ b ∧
    ∃ E : Set ℝ, volume E ≠ ⊤ ∧ ((Real.log n)^16)^2 * volume.real E ≤ C * (4*n) ∧
      outside n h ((Real.log n)^16) E

theorem moment (a : RealStarts) : ShortMoment := by
  obtain ⟨C,hc,ht⟩ := a
  refine ⟨1+C,by positivity,?_⟩
  filter_upwards [ht] with n hn
  obtain ⟨b,h,hb,bn,bs,hh,hn,hs,E,fin,c,g⟩ := hn
  refine ⟨b,h,hb,bn,bs,hh,hs,?_⟩
  intro r hr inst
  obtain ⟨B,count,ok⟩ := common n h hn _ E fin g
  apply exceptional _ _ _ _ B _ _ (ceiling n h r)
  · simpa using (mul_le_mul_of_nonneg_left count (sq_nonneg _)).trans c
  · intro x hx
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (ok x hx r hr) 2

theorem powerBound (a : RealStarts) : ArcPower := by
  exact arc (moment a)

theorem crossing (a : RealStarts) :
    TileMean.avg =O[atTop] (fun n : ℕ => (n:ℝ)/(Real.log n)^4) := by
  exact ShortArc.crossing (moment a)

end CellArc

#print axioms CellArc.floorCell
#print axioms CellArc.cyclic
#print axioms CellArc.early
#print axioms CellArc.disjointCells
#print axioms CellArc.charge
#print axioms CellArc.ceiling
#print axioms CellArc.common
#print axioms CellArc.moment
#print axioms CellArc.powerBound
#print axioms CellArc.crossing
