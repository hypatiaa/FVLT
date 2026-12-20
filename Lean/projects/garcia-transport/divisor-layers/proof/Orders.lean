import WireLift

namespace AtlasPairs.SupercharUnconditional.FixedHeight
open Finset
noncomputable section

-- Outermost (largest) prime first. The root is the unpeeled cofactor.
def height (r : ℕ) : List ℕ → ℕ
  | [] => r
  | q :: qs => height r qs * q

def legal (r : ℕ) : List ℕ → Prop
  | [] => 0 < r
  | q :: qs => q.Prime ∧ q.Coprime 6 ∧ height r qs < q ∧ legal r qs

def gain (q : ℕ) : ℝ := (q:ℝ)/(q+1)^2

def predict (r : ℕ) (seed : ℝ) : List ℕ → ℝ
  | [] => seed
  | q :: qs => wire (height r qs * q) (height r qs) - gain q * predict r seed qs

def coeff : List ℕ → ℝ
  | [] => 1
  | q :: qs => -gain q * coeff qs

-- Absolute sum of all terms below the outermost relaxed wire.
def inherited (r : ℕ) : List ℕ → ℝ
  | [] => 0
  | q :: qs => gain q * (|headTerm r qs| + inherited r qs)
where
  headTerm (r : ℕ) : List ℕ → ℝ
    | [] => wire r r
    | q :: qs => wire (height r qs * q) (height r qs)

theorem height_pos {r : ℕ} {qs : List ℕ} (h : legal r qs) : 0 < height r qs := by
  induction qs with
  | nil => exact h
  | cons q qs ih =>
    obtain ⟨hq,_,_,hs⟩ := h
    exact Nat.mul_pos (ih hs) hq.pos

theorem compose_wire {r : ℕ} {qs : List ℕ} (h : legal r qs) :
    wire (height r qs) (height r qs) = predict r (wire r r) qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨hq,h6,hl,hs⟩ := h
    have he := exact_lift (height_pos hs) hl hq h6
    rw [lift_factor hq h6,ih hs] at he
    rw [height,predict,gain]
    linarith

theorem seed_transport (r : ℕ) (u v : ℝ) (qs : List ℕ) :
    predict r u qs - predict r v qs = coeff qs * (u-v) := by
  induction qs with
  | nil => simp [predict,coeff]
  | cons q qs ih =>
    simp only [predict,coeff]
    rw [mul_assoc,← ih]
    ring

theorem gain_bounds {q : ℕ} (hq : q.Prime) (hc : q.Coprime 6) :
    0 < gain q ∧ gain q ≤ 1/6 ∧ gain q ≤ 1/q := by
  have h5 : 5 ≤ q := by
    by_contra! hb
    interval_cases q <;> first | exact absurd hq (by decide) | exact absurd hc (by decide)
  have ht : (5:ℝ) ≤ q := by exact_mod_cast h5
  have hp : (0:ℝ) < q := by linarith
  unfold gain
  refine ⟨by positivity,?_,?_⟩
  · field_simp
    nlinarith
  · field_simp
    nlinarith

theorem seed_decay {r : ℕ} {qs : List ℕ} (h : legal r qs) :
    |coeff qs| ≤ (1/6:ℝ)^qs.length := by
  induction qs with
  | nil => simp [coeff]
  | cons q qs ih =>
    obtain ⟨hq,h6,_,hs⟩ := h
    obtain ⟨hg,hb,_⟩ := gain_bounds hq h6
    rw [coeff,abs_mul,abs_neg,abs_of_pos hg,List.length_cons,pow_succ',]
    exact mul_le_mul hb (ih hs) (abs_nonneg _) (by norm_num)

theorem wire_cap (n m : ℕ) (hn : 0 < n) : |wire n m| ≤ 1 := by
  unfold wire
  have hc : (allowed n m).card ≤ n := by
    exact (card_le_card (filter_subset _ _)).trans (by simp)
  calc
    _ ≤ ∑ a ∈ allowed n m, |edge n a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ allowed n m, 1/(n:ℝ) := sum_le_sum fun _ ha => edge_cap ha
    _ ≤ (n:ℝ)*(1/n) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = 1 := by field_simp
theorem head_cap {r : ℕ} {qs : List ℕ} (h : legal r qs) :
    |inherited.headTerm r qs| ≤ 1 := by
  cases qs <;> exact wire_cap _ _ (height_pos h)

theorem inherited_cap {r : ℕ} {qs : List ℕ} (h : legal r qs) :
    inherited r qs ≤ 1/5 := by
  induction qs with
  | nil => norm_num [inherited]
  | cons q qs ih =>
    obtain ⟨hq,h6,_,hs⟩ := h
    obtain ⟨hg,hb,_⟩ := gain_bounds hq h6
    rw [inherited]
    exact (mul_le_mul_of_nonneg_left (add_le_add (head_cap hs) (ih hs)) hg.le).trans
      (by linarith)

def correction (r : ℕ) (qs : List ℕ) :=
  inherited.headTerm r qs - wire (height r qs) (height r qs)

theorem correction_cap {r : ℕ} {qs : List ℕ} (h : legal r qs) :
    |correction r qs| ≤ inherited r qs := by
  induction qs with
  | nil => simp [correction,inherited.headTerm,height,inherited]
  | cons q qs ih =>
    obtain ⟨hq,h6,hl,hs⟩ := h
    have he := exact_lift (height_pos hs) hl hq h6
    rw [lift_factor hq h6] at he
    have hg := (gain_bounds hq h6).1
    rw [correction,inherited.headTerm,height,he,abs_mul,inherited]
    change |gain q| * _ ≤ _
    rw [abs_of_pos hg]
    apply mul_le_mul_of_nonneg_left _ hg.le
    have ht := abs_sub_le (wire (height r qs) (height r qs)) (inherited.headTerm r qs) 0
    rw [sub_zero,sub_zero,abs_sub_comm] at ht
    unfold correction at ih
    linarith [ih hs]

theorem layer_bound {r n : ℕ} {qs : List ℕ} (h : legal r qs) (he : height r qs = n+1) :
    inherited r qs ≤ 12/5 * (Real.sqrt (n+1) - Real.sqrt n) := by
  have hs := Real.sqrt_le_sqrt (show (n:ℝ) ≤ n+1 by linarith)
  cases qs with
  | nil => rw [inherited]; linarith
  | cons q qs =>
    obtain ⟨hq,h6,hl,ht⟩ := h
    obtain ⟨hg,_,hb⟩ := gain_bounds hq h6
    rw [inherited]
    apply (mul_le_mul_of_nonneg_left (add_le_add (head_cap ht) (inherited_cap ht)) hg.le).trans
    have hq' : (0:ℝ) < q := by exact_mod_cast hq.pos
    have hl' : n+1 ≤ q^2 := by rw [sq,← he,height]; exact Nat.mul_le_mul_right _ hl.le
    have hr : Real.sqrt (n+1) ≤ q :=
      Real.sqrt_le_iff.mpr ⟨hq'.le, by exact_mod_cast hl'⟩
    have ht' : 1/(q:ℝ) ≤ 2*(Real.sqrt (n+1)-Real.sqrt n) := by
      apply (div_le_iff₀ hq').mpr
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n+1 by positivity),
        Real.sq_sqrt (show (0:ℝ) ≤ n by positivity),
        mul_nonneg (sub_nonneg.mpr hs) (show (0:ℝ) ≤ 2*q-(Real.sqrt (n+1)+Real.sqrt n) by linarith)]
    linarith

theorem expanded_orders (R : ℕ → ℕ) (P : ℕ → List ℕ) (label : ℕ → ℕ)
    (h : ∀ i, legal (R i) (P i)) (he : ∀ i, height (R i) (P i) = i+1)
    (a b : ℕ) (hab : a ≤ b) :
    (∑ m ∈ (Ico a b).image label, ∑ i ∈ Ico a b with label i = m, inherited (R i) (P i)) ≤ 12/5 * (Real.sqrt b - Real.sqrt a) := by
  rw [sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem label hi)]
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b h' ih =>
    rw [sum_Ico_succ_top h']
    push_cast
    linarith [layer_bound (h b) (he b)]

def parent (r : ℕ) : List ℕ → ℕ
  | [] => r
  | _ :: qs => height r qs

theorem net_step {r n : ℕ} {qs : List ℕ} (h : legal r qs) (he : height r qs = n+1) :
    |correction r qs| ≤ 2 * (Real.sqrt (n+1) - Real.sqrt n) := by
  let m : ℕ → ℕ := fun k => if k = n+1 then parent r qs else k
  have hm : admissible m := by
    intro k _
    by_cases hk : k = n+1
    · subst k
      simp only [m,ite_true]
      cases qs with
      | nil => exact Or.inl he
      | cons q qs =>
        obtain ⟨hq,_,hl,_⟩ := h
        exact Or.inr ⟨q,hq,he.symm,hl.le⟩
    · exact Or.inl (by simp [m,hk])
  have hb := step_budget hm n
  rw [step_wire,← he] at hb
  have hm' : m (height r qs) = parent r qs := by simp [m,he]
  rw [hm'] at hb
  cases qs <;> exact hb

theorem across_orders (R : ℕ → ℕ) (P : ℕ → List ℕ) (label : ℕ → ℕ)
    (h : ∀ i, legal (R i) (P i)) (he : ∀ i, height (R i) (P i) = i+1)
    (a b : ℕ) (hab : a ≤ b) :
    (∑ m ∈ (Ico a b).image label, |∑ i ∈ Ico a b with label i = m,
      correction (R i) (P i)|) ≤ 2 * (Real.sqrt b - Real.sqrt a) := by
  calc
    _ ≤ ∑ m ∈ (Ico a b).image label, ∑ i ∈ Ico a b with label i = m,
        |correction (R i) (P i)| := sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Ico a b, |correction (R i) (P i)| :=
      sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem label hi) _
    _ ≤ _ := by
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ b h' ih =>
        rw [sum_Ico_succ_top h']
        push_cast
        linarith [net_step (h b) (he b)]

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius
def bandOrder (X y m : ℕ) : ℤ :=
  ∑ n ∈ Ioc (X/2) X with n.Coprime 6 ∧ n / Nat.gcd n (Nat.factorial y) = m, μ n

theorem opposite_orders :
    correction 1 [31] = correction 5 [7] ∧
    bandOrder 35 3 31 = -1 ∧ bandOrder 35 3 35 = 1 := by
  have hz : wire 1 1 = 0 := by simp [wire,allowed]
  have hw : wire 5 5 = 0 := by
    have h : allowed 5 5 = ∅ := by decide
    simp [wire,h]
  constructor
  · simp only [correction,inherited.headTerm,height]
    rw [exact_lift (p:=1) (q:=31) (by decide) (by decide) (by decide) (by decide),
        exact_lift (p:=5) (q:=7) (by decide) (by decide) (by decide) (by decide),hz,hw]
    ring
  · decide +kernel

theorem singleton_order {X y m : ℕ} (hm : m ∈ Ioc (X/2) X) (h6 : m.Coprime 6)
    (hy : m.Coprime (Nat.factorial y)) : bandOrder X y m = μ m := by
  unfold bandOrder
  rw [sum_eq_single_of_mem m (mem_filter.mpr ⟨hm,h6,by rw [hy.gcd_eq_one, Nat.div_one]⟩)]
  intro n hn hne
  obtain ⟨hi,_,he⟩ := mem_filter.mp hn
  have hn' := mem_Ioc.mp hi
  have hm' := mem_Ioc.mp hm
  have he' := Nat.div_mul_cancel (Nat.gcd_dvd_left n (Nat.factorial y))
  rw [he] at he'
  have hp := Nat.gcd_pos_of_pos_left (Nat.factorial y) (show 0 < n by omega)
  by_cases ho : Nat.gcd n (Nat.factorial y) = 1
  · rw [ho,mul_one] at he'
    exact (hne he'.symm).elim
  have := Nat.mul_le_mul_left m (show 2 ≤ Nat.gcd n (Nat.factorial y) by omega)
  omega

theorem no_correction_decoder : ¬ ∃ f : ℝ → ℤ,
    f (correction 1 [31]) = bandOrder 35 3 31 ∧
    f (correction 5 [7]) = bandOrder 35 3 35 := by
  rintro ⟨f,h,k⟩
  obtain ⟨he,ha,hb⟩ := opposite_orders
  rw [he,k,ha,hb] at h
  omega

end
end AtlasPairs.SupercharUnconditional.FixedHeight
