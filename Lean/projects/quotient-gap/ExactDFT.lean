import DualBand

open ZMod AddChar ComplexConjugate Filter Asymptotics BlockArc
noncomputable section
namespace ExactDFT

variable {N : ℕ} [NeZero N]

def power (f : ZMod N → ℂ) := ∑ t, ‖f t‖^2
def box (b : ℕ) (f : ZMod N → ℂ) (t : ZMod N) := ∑ j ∈ Finset.range b, f (t+j)
def gain (b : ℕ) (k : ZMod N) := ∑ j ∈ Finset.range b, stdAddChar k ^ j
def low (b : ℕ) (D : ℝ) (f : ZMod N → ℂ) :=
  ∑ k : ZMod N, if b * ‖stdAddChar k - 1‖ ≤ 2*D then ‖dft f k‖^2 else 0

theorem transpose (f g : ZMod N → ℂ) :
    (∑ k, dft f k * g k) = ∑ j, f j * dft g j := by
  simp only [dft_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm j k]
  ring

theorem parseval (f : ZMod N → ℂ) : power (dft f) = N * power f := by
  have h (j : ZMod N) : dft (fun k => conj (dft f k)) j = (N:ℂ)*conj (f j) := by
    have q : dft (fun k => conj (dft f k)) j = conj (dft (dft f) (-j)) := by
      simp only [dft_apply, smul_eq_mul, map_sum, map_mul, mul_neg, neg_neg]
      simp only [map_neg_eq_conj]
    rw [q,dft_dft]
    simp
  apply Complex.ofReal_inj.mp
  simp only [power, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.sq_norm, ← Complex.mul_conj]
  rw [transpose f (fun k => conj (dft f k)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [h]; ring

theorem shift (f : ZMod N → ℂ) (k : ZMod N) (j : ℕ) :
    dft (fun t : ZMod N => f (t+(j : ZMod N))) k = stdAddChar k ^ j * dft f k := by
  simp only [dft_apply, smul_eq_mul, Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight (j : ZMod N))
  intro t
  simp only [show (Equiv.addRight (j : ZMod N)) t = t + (j : ZMod N) from rfl, ← map_nsmul_eq_pow, nsmul_eq_mul,
    ← mul_assoc, ← map_add_eq_mul]
  congr 2
  ring

theorem multiplier (f : ZMod N → ℂ) (b : ℕ) (k : ZMod N) :
    dft (box b f) k = gain b k * dft f k := by
  unfold gain
  rw [Finset.sum_mul]
  simp_rw [← shift]
  simp only [dft_apply,box,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem cap (b : ℕ) (k : ZMod N) : ‖gain b k‖ ≤ b := by
  apply (norm_sum_le _ _).trans
  simp [norm_pow, AddChar.norm_apply]

theorem tail (b : ℕ) (k : ZMod N) (D : ℝ) (hd : 0 < D)
    (hi : 2*D < b * ‖stdAddChar k - 1‖) : ‖gain b k‖*D ≤ b := by
  have h : ‖gain b k‖*‖stdAddChar k - 1‖ ≤ 2 := by
    rw [← norm_mul,gain,geom_sum_mul]
    exact (norm_sub_le _ _).trans (by simp [norm_pow,AddChar.norm_apply]; norm_num)
  have e : 0 < ‖stdAddChar k - 1‖ := by
    by_contra! a
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) b) a]
  apply le_of_mul_le_mul_right _ e
  nlinarith [mul_le_mul_of_nonneg_right h hd.le]

theorem split (f : ZMod N → ℂ) (b : ℕ) (D : ℝ) (hd : 0 < D) :
    D^2 * power (dft (box b f)) ≤ (b:ℝ)^2 * (D^2 * low b D f + power (dft f)) := by
  unfold power low
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  rw [multiplier,norm_mul,mul_pow]
  split_ifs with h
  · have a := pow_le_pow_left₀ (norm_nonneg _) (cap b k) 2
    have z := mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ D^2 * ‖dft f k‖^2)
    nlinarith [mul_nonneg (sq_nonneg (b:ℝ)) (sq_nonneg ‖dft f k‖)]
  · have a := pow_le_pow_left₀ (by positivity) (tail b k D hd (lt_of_not_ge h)) 2
    nlinarith [mul_le_mul_of_nonneg_right a (sq_nonneg ‖dft f k‖)]

def signal (n r : ℕ) (x : ZMod N) : ℂ :=
  if n ≤ x.val then (weight r x.val : ℂ) else 0

theorem bounded (n r : ℕ) :
    power (signal (N := N) n r) ≤ (N:ℝ) := by
  calc
    _ ≤ ∑ _x : ZMod N, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      unfold signal
      split
      · rw [Complex.norm_real,Real.norm_eq_abs]
        exact pow_le_one₀ (abs_nonneg _) (DualBand.weightBound _ _)
      · simp
    _ = _ := by simp [ZMod.card]

omit [NeZero N] in
theorem nowrap (n r b t : ℕ) (eq : N = 4*n) (hb : b ≤ n)
    (ht : t ∈ DualBand.starts n) :
    box b (signal (N := N) n r) t = (run (weight r) t b : ℂ) := by
  have a := Finset.mem_Icc.mp ht
  unfold box run
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have u := Finset.mem_range.mp hj
  unfold signal
  rw [← Nat.cast_add, val_natCast_of_lt (by omega : t+j < N), ite_eq_left (by omega)]

theorem moment (n r b : ℕ) (eq : N = 4*n) (hb : b ≤ n) :
    (DualBand.response n b r)^2 ≤ (N:ℝ) * power (box b (signal (N := N) n r)) := by
  let g := box b (signal (N := N) n r)
  let S := (DualBand.starts n).image (fun t : ℕ => (t : ZMod N))
  have inj : Set.InjOn (fun t : ℕ => (t : ZMod N)) (DualBand.starts n : Set ℕ) := by
    intro i hi j hj h
    have a := Finset.mem_Icc.mp hi
    have c := Finset.mem_Icc.mp hj
    have nz := NeZero.ne N
    have p : (i : ZMod N).val = (j : ZMod N).val := congrArg ZMod.val h
    rwa [val_natCast_of_lt (by omega : i < N), val_natCast_of_lt (by omega : j < N)] at p
  have e : DualBand.response n b r = ∑ x ∈ S, ‖g x‖ := by
    unfold S g
    rw [Finset.sum_image inj]
    apply Finset.sum_congr rfl
    intro t ht
    rw [nowrap n r b t eq hb ht,Complex.norm_real,Real.norm_eq_abs]
  have m := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun x => ‖g x‖)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at m
  rw [e]
  apply m.trans
  apply mul_le_mul _ _ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  · exact_mod_cast (show S.card ≤ N by simpa [ZMod.card] using Finset.card_le_univ S)
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => sq_nonneg _)

theorem bound (n r b : ℕ) (eq : N = 4*n) (hb : b ≤ n) (C D : ℝ)
    (hc : 0 ≤ C) (hd : 0 < D)
    (h : D^2 * low b D (signal (N := N) n r) ≤ C * (N:ℝ)^2) :
    DualBand.response n b r ≤ 4*(C+1)*n*b/D := by
  let f := signal (N := N) n r
  have g := split f b D hd
  rw [parseval,parseval] at g
  have s : (N:ℝ) * power f ≤ (N:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (bounded n r) (by positivity)
  have v := g.trans (mul_le_mul_of_nonneg_left (add_le_add h s) (sq_nonneg _))
  have w := (mul_le_mul_of_nonneg_left (moment n r b eq hb) (sq_nonneg D)).trans v
  apply (le_div_iff₀ hd).mpr
  apply le_of_sq_le_sq _ (by positivity)
  rw [show (N:ℝ) = 4*(n:ℝ) by exact_mod_cast eq] at w
  nlinarith [mul_nonneg (show 0 ≤ C^2+C by positivity) (sq_nonneg ((n:ℝ)*b))]

def ArcPower : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∃ b : ℕ, 0 < b ∧ b ≤ n ∧
    4*b*(Real.log n)^8 ≤ Real.sqrt n ∧
    ∀ r : ℕ, r = 1 ∨ r = 5 → ∀ [NeZero (4*n)],
    ((Real.log n)^16)^2 * low b ((Real.log n)^16) (signal (N := 4*n) n r)
      ≤ C * ((4*n:ℕ):ℝ)^2

theorem fixed (h : ArcPower) : FixedMean := by
  obtain ⟨C,hc,ht⟩ := h
  refine ⟨8*(C+1),by positivity,?_⟩
  filter_upwards [ht,eventually_gt_atTop 1] with n q p
  have nz : NeZero (4*n) := ⟨by omega⟩
  have l : 0 < Real.log n := Real.log_pos (by exact_mod_cast p)
  obtain ⟨b,hb,bu,sz,lo⟩ := q
  refine ⟨b,hb,sz,?_⟩
  rw [DualBand.separate]
  have a := bound n 1 b rfl bu C ((Real.log n)^16) hc (by positivity) (lo 1 (.inl rfl))
  have c := bound n 5 b rfl bu C ((Real.log n)^16) hc (by positivity) (lo 5 (.inr rfl))
  exact (add_le_add a c).trans (le_of_eq (by ring))

theorem majorArc (h : ArcPower) : TileMean.MajorArc := by
  exact BlockArc.major (fixed h)

theorem crossing (h : ArcPower) :
    TileMean.avg =O[atTop] (fun n : ℕ => (n:ℝ)/(Real.log n)^4) := by
  exact TileMean.fromMajorArc (majorArc h)

theorem near (z : ℂ) (hz : ‖z‖ = 1) (j : ℕ) :
    ‖z^j-1‖ ≤ j * ‖z-1‖ := by
  rw [← geom_sum_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  simp [norm_pow,hz]

theorem gainLower (k : ZMod N) (h : ℕ)
    (small : h * ‖stdAddChar k - 1‖ ≤ 1/2) : (h:ℝ)/2 ≤ ‖gain h k‖ := by
  have q : ‖gain h k - (h:ℂ)‖ ≤ (h:ℝ)/2 := by
    unfold gain
    rw [show (h:ℂ) = ∑ _i ∈ Finset.range h, (1:ℂ) by simp, ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i ∈ Finset.range h, (1:ℝ)/2 := by
        apply Finset.sum_le_sum
        intro j hj
        exact (near _ (norm_apply _ _) j).trans ((mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.mem_range.mp hj).le : (j:ℝ) ≤ h) (norm_nonneg _)).trans small)
      _ = _ := by simp; ring
  have r := norm_sub_norm_le (h:ℂ) (gain h k)
  rw [norm_sub_rev,Complex.norm_natCast] at r
  linarith

theorem reverseBound (b h : ℕ) (D : ℝ) (hb : 0 < b)
    (hs : 4*h*D ≤ (b:ℝ)) (f : ZMod N → ℂ) :
    ((h:ℝ)/2)^2 * low b D f ≤ N * power (box h f) := by
  rw [← parseval]
  unfold low power
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  split_ifs with q
  · have a : h * ‖stdAddChar k - 1‖ ≤ 1/2 := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < b by positivity)
      nlinarith [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg h)]
    rw [multiplier,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (gainLower k h a) 2)
      (sq_nonneg _)
  · rw [mul_zero]
    exact sq_nonneg _

end ExactDFT

#print axioms ExactDFT.transpose
#print axioms ExactDFT.parseval
#print axioms ExactDFT.shift
#print axioms ExactDFT.multiplier
#print axioms ExactDFT.cap
#print axioms ExactDFT.tail
#print axioms ExactDFT.split
#print axioms ExactDFT.bounded
#print axioms ExactDFT.nowrap
#print axioms ExactDFT.moment
#print axioms ExactDFT.bound
#print axioms ExactDFT.fixed
#print axioms ExactDFT.majorArc
#print axioms ExactDFT.crossing
#print axioms ExactDFT.near
#print axioms ExactDFT.gainLower
#print axioms ExactDFT.reverseBound
