import BlockArc

open BlockArc Filter Asymptotics
noncomputable section
namespace DualBand

def sites (n : ℕ) := Finset.Ico n (4*n)
def starts (n : ℕ) := Finset.Icc n (3*n)
def response (n b r : ℕ) := ∑ t ∈ starts n, |run (weight r) t b|
def vote (v : ℝ) : ℝ := if v < 0 then -1 else 1
def rolling (n b : ℕ) (u : ℕ → ℝ) (x : ℕ) :=
  ∑ t ∈ starts n, if x ∈ Finset.Ico t (t+b) then u t else 0

theorem separate (n b : ℕ) :
    total n b = response n b 1 + response n b 5 := by
  have e := Finset.sum_Ico_eq_sum_range (mass b) n (n+(2*n+1))
  rw [Nat.add_sub_cancel_left, show n+(2*n+1) = 3*n+1 by omega,
    Finset.Ico_add_one_right_eq_Icc] at e
  unfold total run
  rw [← e]
  exact Finset.sum_add_distrib

theorem voteSpec (x : ℝ) : |vote x| ≤ 1 ∧ x * vote x = |x| := by
  unfold vote
  split
  · rename_i h
    simp [abs_of_neg h]
  · rename_i h
    simp [abs_of_nonneg (le_of_not_gt h)]

theorem collapse (n b : ℕ) (hb : b ≤ n) (f u : ℕ → ℝ) :
    (∑ t ∈ starts n, run f t b * u t) =
      ∑ x ∈ sites n, f x * rolling n b u x := by
  simp only [rolling, Finset.mul_sum]
  rw [Finset.sum_comm (s := sites n)]
  apply Finset.sum_congr rfl
  intro t ht
  have a := Finset.mem_Icc.mp ht
  have sub : Finset.Ico t (t+b) ⊆ sites n := by
    intro x hx
    simp only [sites, Finset.mem_Ico] at *
    omega
  have eq : (∑ x ∈ sites n, f x * (if x ∈ Finset.Ico t (t+b) then u t else 0)) =
      ∑ x ∈ Finset.Ico t (t+b), f x * u t := by
    simp only [mul_ite, mul_zero, ← Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr sub]
  rw [eq, ← Finset.sum_mul, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  rfl

theorem dual (n b r : ℕ) (hb : b ≤ n) :
    response n b r = ∑ x ∈ sites n, weight r x *
      rolling n b (fun t => vote (run (weight r) t b)) x := by
  rw [← collapse n b hb]
  exact Finset.sum_congr rfl fun t _ => (voteSpec _).2.symm

def wave (n k x : ℕ) : ℝ :=
  let angle := Real.pi * (↑(k/2 : ℕ) : ℝ) * Real.log (((x:ℝ)+1)/n)
  if k%2 = 0 then Real.cos angle else Real.sin angle

def modes (K : ℕ) := Finset.range (2*K+2)
def coeff (n r k : ℕ) := ∑ x ∈ sites n, weight r x * wave n k x
def synth (n K : ℕ) (a : ℕ → ℝ) (x : ℕ) :=
  ∑ k ∈ modes K, a k * wave n k x

theorem pair (n r K : ℕ) (a : ℕ → ℝ) :
    (∑ x ∈ sites n, weight r x * synth n K a x) =
      ∑ k ∈ modes K, a k * coeff n r k := by
  simp only [synth,coeff,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem weightBound (r x : ℕ) : |weight r x| ≤ 1 := by
  unfold weight
  split
  · exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := x+1))
  · simp

theorem error (n r : ℕ) (f g : ℕ → ℝ) (e : ℝ)
    (h : ∀ x ∈ sites n, |f x - g x| ≤ e) :
    (∑ x ∈ sites n, weight r x * f x) ≤ (∑ x ∈ sites n, weight r x * g x) + 3*n*e := by
  rw [← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _x ∈ sites n, e := by
      apply Finset.sum_le_sum
      intro x hx
      rw [← mul_sub]
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (weightBound r x)).trans (h x hx)
    _ = _ := by
      simp only [sites, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      rw [show 4*n-n = 3*n by omega]
      push_cast
      rfl

theorem energy (n r K : ℕ) (a : ℕ → ℝ) (s B C : ℝ)
    (hs : 0 < s) (hb : 0 < B)
    (ha : (∑ k ∈ modes K, (a k)^2) ≤ 2*B^2)
    (hf : (∑ k ∈ modes K, (coeff n r k)^2) ≤ C*s^2) :
    (∑ k ∈ modes K, a k * coeff n r k) ≤ (2+C)*B*s := by
  have q : 2*s*B * (∑ k ∈ modes K, a k * coeff n r k) ≤
      s^2*(∑ k ∈ modes K, (a k)^2) + B^2*(∑ k ∈ modes K, (coeff n r k)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    nlinarith [sq_nonneg (s*a k-B*coeff n r k)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*s*B by positivity)
  have p := add_le_add (mul_le_mul_of_nonneg_left ha (sq_nonneg s))
    (mul_le_mul_of_nonneg_left hf (sq_nonneg B))
  have v := (q.trans p)
  nlinarith [sq_nonneg (s*B), mul_nonneg (sq_nonneg B)
    ((Finset.sum_nonneg (s := modes K) (fun k _ => sq_nonneg (coeff n r k))).trans hf)]

def Approx (n b K : ℕ) : Prop :=
  ∀ u : ℕ → ℝ, (∀ t, |u t| ≤ 1) → ∃ a : ℕ → ℝ,
    (∑ k ∈ modes K, (a k)^2) ≤ 2*(b:ℝ)^2 ∧
    ∀ x ∈ sites n, |rolling n b u x - synth n K a x| ≤ b/(Real.log n)^16

def Power (n K : ℕ) (C : ℝ) : Prop :=
  ∀ r : ℕ, r = 1 ∨ r = 5 →
    (∑ k ∈ modes K, (coeff n r k)^2) ≤ C*((n:ℝ)/(Real.log n)^16)^2

def Joint : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∃ b K : ℕ, 0 < b ∧ b ≤ n ∧
    4*b*(Real.log n)^8 ≤ Real.sqrt n ∧ Approx n b K ∧ Power n K C

theorem channel (n b K r : ℕ) (C : ℝ) (hn : 1 < n) (hb : 0 < b) (h : b ≤ n)
    (hr : r = 1 ∨ r = 5) (ha : Approx n b K) (hp : Power n K C) :
    response n b r ≤ (5+C)*n*b/(Real.log n)^16 := by
  have pl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  obtain ⟨a,qa,ea⟩ := ha (fun t => vote (run (weight r) t b)) (fun _ => (voteSpec _).1)
  rw [dual n b r h]
  apply (error n r _ _ _ ea).trans
  rw [pair]
  have q := energy n r K a ((n:ℝ)/(Real.log n)^16) b C
    (by positivity) (by positivity) qa (hp r hr)
  exact (add_le_add_left q _).trans (le_of_eq (by ring))

theorem fixed (j : Joint) : FixedMean := by
  obtain ⟨C,hC,h⟩ := j
  refine ⟨2*(5+C), by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 1] with n hn p
  obtain ⟨b,K,hb,u,l,a,q⟩ := hn
  refine ⟨b,hb,l,?_⟩
  rw [separate]
  exact (add_le_add (channel n b K 1 C p hb u (.inl rfl) a q)
    (channel n b K 5 C p hb u (.inr rfl) a q)).trans (le_of_eq (by ring))

theorem majorArc (j : Joint) : TileMean.MajorArc := by
  exact BlockArc.major (fixed j)

theorem crossing (j : Joint) :
    TileMean.avg =O[atTop] (fun n : ℕ => (n:ℝ)/(Real.log n)^4) := by
  exact TileMean.fromMajorArc (majorArc j)

end DualBand

#print axioms DualBand.separate
#print axioms DualBand.voteSpec
#print axioms DualBand.collapse
#print axioms DualBand.dual
#print axioms DualBand.pair
#print axioms DualBand.weightBound
#print axioms DualBand.error
#print axioms DualBand.energy
#print axioms DualBand.channel
#print axioms DualBand.fixed
#print axioms DualBand.majorArc
#print axioms DualBand.crossing
