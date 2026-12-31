import ExactDFT

open ZMod AddChar ComplexConjugate Filter Asymptotics ExactDFT
noncomputable section
namespace TernaryArc

variable {N : ℕ} [NeZero N]

def w : ℂ := ⟨-1/2, Real.sqrt 3 / 2⟩
def spin (f g : ZMod N → ℂ) (x : ZMod N) := w * f x + conj w * g x

theorem cube : w^3 = 1 ∧ w ≠ 1 := by
  have q := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor
  · rw [pow_succ,sq]
    apply Complex.ext
    · simp [w,Complex.mul_re,Complex.mul_im]
      linear_combination 3/8*q
    · simp [w,Complex.mul_re,Complex.mul_im]
      linear_combination -(Real.sqrt 3)/8*q
  · intro h
    have := congrArg Complex.re h
    norm_num [w] at this

theorem frame (a b : ℂ) :
    ‖a+b‖^2 + ‖w*a+conj w*b‖^2 + ‖conj w*a+w*b‖^2 =
    3*(‖a‖^2+‖b‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,w]
  have q := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  linear_combination (a.re^2+a.im^2+b.re^2+b.im^2-2*a.re*b.re-2*a.im*b.im)/2 * q

theorem spinDFT (f g : ZMod N → ℂ) (k : ZMod N) :
    dft (spin f g) k = w*dft f k + conj w*dft g k := by
  simp only [dft_apply, spin,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem three (b : ℕ) (D : ℝ) (f g : ZMod N → ℂ) :
    low b D (f+g) + low b D (spin f g) + low b D (spin g f) =
    3*(low b D f + low b D g) := by
  unfold low
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs
  · rw [map_add,Pi.add_apply,spinDFT,spinDFT,add_comm (w*dft g k)]
    exact frame _ _
  · ring

theorem reflected (b : ℕ) (D : ℝ) (f : ZMod N → ℂ) :
    low b D (fun x => conj (f x)) = low b D f := by
  unfold low
  apply Fintype.sum_equiv (Equiv.neg _)
  intro k
  have a : dft (fun x => conj (f x)) k = conj (dft f (-k)) := by
    simp only [dft_apply,smul_eq_mul,map_sum,map_mul,mul_neg,neg_neg,map_neg_eq_conj]
  have t : ‖stdAddChar (-k) - 1‖ = ‖stdAddChar k - 1‖ := by
    rw [map_neg_eq_conj, ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj,map_one]
  simp only [Equiv.neg_apply,a,Complex.norm_conj,t]

omit [NeZero N] in
theorem realSpin (n : ℕ) (x : ZMod N) :
    conj (spin (signal n 1) (signal n 5) x) = spin (signal n 5) (signal n 1) x := by
  by_cases h : n ≤ x.val <;> simp [spin,signal,h,add_comm]

theorem two (n b : ℕ) (D : ℝ) :
    let f := signal (N := N) n 1
    let g := signal (N := N) n 5
    low b D (f+g) + 2*low b D (spin f g) = 3*(low b D f + low b D g) := by
  intro f g
  have a : spin g f = fun x => conj (spin f g x) := funext fun x => (realSpin n x).symm
  have q := three b D f g
  rw [a,reflected] at q
  linarith

theorem binary (b : ℕ) (D : ℝ) (f g : ZMod N → ℂ) :
    low b D (f+g) + low b D (f-g) = 2*(low b D f + low b D g) := by
  unfold low
  simp only [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs
  · rw [map_add,map_sub,Pi.add_apply,Pi.sub_apply]
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im]
    ring
  · ring

theorem levels (E R : ℕ → ℝ) (h : ∀ j, E j + R j = 2*E (j+1)) (J : ℕ) :
    E 0 + ∑ j ∈ Finset.range J, 2^j * R j = 2^J * E J := by
  induction J with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ]
    linear_combination 2^j * h j

theorem nonneg (b : ℕ) (D : ℝ) (f : ZMod N → ℂ) : 0 ≤ low b D f := by
  apply Finset.sum_nonneg
  intro k _
  split <;> positivity

def combined (n b : ℕ) (D : ℝ) : ℝ :=
  let f := signal (N := N) n 1
  let g := signal (N := N) n 5
  low b D (f+g) + 2*low b D (spin f g)

theorem exactCost (n b : ℕ) (D : ℝ) :
    combined (N := N) n b D = 3*(low b D (signal (N := N) n 1) +
      low b D (signal (N := N) n 5)) := by
  exact two n b D

def CarrierPower : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∃ b : ℕ, 0 < b ∧ b ≤ n ∧
    4*b*(Real.log n)^8 ≤ Real.sqrt n ∧ ∀ [NeZero (4*n)],
      ((Real.log n)^16)^2 * combined (N := 4*n) n b ((Real.log n)^16)
        ≤ C * ((4*n:ℕ):ℝ)^2

theorem toArc (h : CarrierPower) : ArcPower := by
  obtain ⟨C,hc,ht⟩ := h
  refine ⟨C,hc,?_⟩
  filter_upwards [ht] with n q
  obtain ⟨b,hb,bu,sz,a⟩ := q
  refine ⟨b,hb,bu,sz,?_⟩
  intro r hr nz
  apply le_trans _ a
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [exactCost]
  have p := nonneg b ((Real.log n)^16) (signal (N := 4*n) n 1)
  have v := nonneg b ((Real.log n)^16) (signal (N := 4*n) n 5)
  rcases hr with rfl|rfl <;> linarith

theorem fromArc (h : ArcPower) : CarrierPower := by
  obtain ⟨C,hc,ht⟩ := h
  refine ⟨6*C,by positivity,?_⟩
  filter_upwards [ht] with n q
  obtain ⟨b,hb,bu,sz,a⟩ := q
  refine ⟨b,hb,bu,sz,?_⟩
  intro nz
  rw [exactCost]
  linear_combination 3 * a 1 (.inl rfl) + 3 * a 5 (.inr rfl)

theorem equivalent : CarrierPower ↔ ArcPower := by
  exact ⟨toArc,fromArc⟩

theorem crossing (h : CarrierPower) :
    TileMean.avg =O[atTop] (fun n : ℕ => (n:ℝ)/(Real.log n)^4) := by
  exact ExactDFT.crossing (toArc h)

def part (f : ZMod N → ℂ) (q r : ℕ) (x : ZMod N) :=
  if (x.val+1)%q = r then f x else 0

omit [NeZero N] in
theorem partition (f : ZMod N → ℂ) (q r : ℕ) (hq : 0 < q) (hr : r < q) :
    part f q r = part f (2*q) r + part f (2*q) (q+r) := by
  funext x
  let m := x.val+1
  have e : m%q = m%(2*q)%q := (Nat.mod_mod_of_dvd m (dvd_mul_left q 2)).symm
  have u := Nat.mod_lt m (by omega : 0 < 2*q)
  have v : m%(2*q) < q ∨ q ≤ m%(2*q) := lt_or_ge _ _
  unfold part
  rw [Pi.add_apply]
  change (if m%q = r then f x else 0) = (if m%(2*q) = r then f x else 0) +
    (if m%(2*q) = q+r then f x else 0)
  rcases v with a|a
  · rw [Nat.mod_eq_of_lt a] at e
    rw [e,ite_eq_right (by omega : m%(2*q) ≠ q+r),add_zero]
  · rw [Nat.mod_eq_sub_mod a, Nat.mod_eq_of_lt (by omega : m%(2*q)-q < q)] at e
    rw [ite_eq_right (by omega : m%(2*q) ≠ r),zero_add]
    split_ifs <;> first | rfl | omega

def layer (f : ZMod N → ℂ) (b : ℕ) (D : ℝ) (q : ℕ) :=
  ∑ r ∈ Finset.range q, low b D (part f q r)
def detail (f : ZMod N → ℂ) (b : ℕ) (D : ℝ) (q : ℕ) :=
  ∑ r ∈ Finset.range q, low b D (part f (2*q) r - part f (2*q) (q+r))

theorem refineLayer (f : ZMod N → ℂ) (b : ℕ) (D : ℝ) (q : ℕ) (hq : 0 < q) :
    layer f b D q + detail f b D q = 2*layer f b D (2*q) := by
  unfold layer detail
  rw [show Finset.range (2*q) = Finset.range (q+q) by rw [two_mul], Finset.sum_range_add]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [partition f q r hq (Finset.mem_range.mp hr)]
  exact binary _ _ _ _

theorem ladder (f : ZMod N → ℂ) (b : ℕ) (D : ℝ) (J : ℕ) :
    layer f b D 3 + ∑ j ∈ Finset.range J, 2^j * detail f b D (3*2^j) =
      2^J * layer f b D (3*2^J) := by
  have a (j : ℕ) : layer f b D (3*2^j) + detail f b D (3*2^j) =
      2*layer f b D (3*2^(j+1)) := by
    rw [show 3*2^(j+1) = 2*(3*2^j) by ring]
    exact refineLayer _ _ _ _ (by positivity)
  simpa only [pow_zero,mul_one] using levels (fun j => layer f b D (3*2^j))
    (fun j => detail f b D (3*2^j)) a J

theorem baseLayer (n b : ℕ) (D : ℝ) :
    let f := signal (N := N) n 1
    let g := signal (N := N) n 5
    layer (f+g) b D 3 = low b D f + low b D g := by
  intro f g
  have p : part (f+g) 3 0 = 0 ∧ part (f+g) 3 1 = f ∧ part (f+g) 3 2 = g := by
    refine ⟨?_,?_,?_⟩ <;> funext x <;>
      simp only [part,Pi.add_apply,Pi.zero_apply,f,g,signal,BlockArc.weight] <;>
      split_ifs <;> first | omega | simp
  rw [layer,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_zero,p.1,p.2.1,p.2.2]
  have z : low b D (0 : ZMod N → ℂ) = 0 := by simp [low]
  rw [z,zero_add,zero_add]

theorem account (n b : ℕ) (D : ℝ) (J : ℕ) :
    let f := signal (N := N) n 1 + signal (N := N) n 5
    combined (N := N) n b D / 3 + ∑ j ∈ Finset.range J, 2^j * detail f b D (3*2^j) =
      2^J * layer f b D (3*2^J) := by
  intro f
  have u := ladder f b D J
  rw [exactCost]
  have v := baseLayer (N := N) n b D
  dsimp only at v
  unfold f at *
  linarith

end TernaryArc

#print axioms TernaryArc.cube
#print axioms TernaryArc.frame
#print axioms TernaryArc.spinDFT
#print axioms TernaryArc.three
#print axioms TernaryArc.reflected
#print axioms TernaryArc.realSpin
#print axioms TernaryArc.two
#print axioms TernaryArc.binary
#print axioms TernaryArc.levels
#print axioms TernaryArc.nonneg
#print axioms TernaryArc.exactCost
#print axioms TernaryArc.toArc
#print axioms TernaryArc.fromArc
#print axioms TernaryArc.equivalent
#print axioms TernaryArc.crossing
#print axioms TernaryArc.partition
#print axioms TernaryArc.refineLayer
#print axioms TernaryArc.ladder
#print axioms TernaryArc.baseLayer
#print axioms TernaryArc.account
