import Mass
namespace AtlasPairs.SupercharUnconditional.FixedHeight.Cores
open Finset ArithmeticFunction
noncomputable section

def slots (b r : ℕ) := (Ico 1 b).filter (fun a => a*r < b)
def shape (b r a : ℕ) : ℝ := max (2*(r:ℝ)/b - 1/(a:ℝ)) 0
def C (d b r : ℕ) := ∑ a ∈ slots b r, Sweep.gate d a * shape b r a

theorem at_anchor (d b : ℕ) : C d b 1 = Sweep.core d b := by
  have he : slots b 1 = Ico 1 b := by
    ext a
    simp [slots]
  simp [C,he,Sweep.core,Sweep.tooth,shape]

theorem empty {b r : ℕ} (d : ℕ) (h : b ≤ r) : C d b r = 0 := by
  have he : slots b r = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨hi,hl⟩ := mem_filter.mp ha
    exact (not_lt_of_ge (h.trans (Nat.le_mul_of_pos_left r (mem_Ico.mp hi).1))) hl
  simp [C,he]

theorem lift_slots (b : ℕ) {r q : ℕ} (hr : 0 < r) (hq : 0 < q) :
    (slots b r).filter (fun a => q ∣ a) = (slots b (q*r)).image (fun a => a*q) := by
  have hm (a : ℕ) : a ∈ slots b r ↔ 1 ≤ a ∧ a*r < b := by
    simp only [slots,mem_filter,mem_Ico]
    have := Nat.le_mul_of_pos_right a hr
    omega
  have hi (a : ℕ) : a*q ∈ slots b r ↔ a ∈ slots b (q*r) := by
    rw [hm,slots,mem_filter,mem_Ico,mul_assoc]
    have hh : 1 ≤ a*q ↔ 1 ≤ a := Nat.mul_pos_iff_of_pos_right hq
    have := Nat.le_mul_of_pos_right a (Nat.mul_pos hq hr)
    omega
  ext a
  constructor
  · intro ha
    obtain ⟨u,rfl⟩ := (mem_filter.mp ha).2
    rw [mul_comm q u] at ha ⊢
    exact mem_image.mpr ⟨u,(hi u).mp (mem_filter.mp ha).1,rfl⟩
  · intro ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨(hi u).mpr hu,dvd_mul_left _ _⟩

theorem gate_mul {d q a : ℕ} (hq : q.Prime) (hc : q.Coprime 6)
    (hd : q.Coprime d) (ha : 0 < a) :
    Sweep.gate d (a*q) = Sweep.gate (d*q) a * coprimeWeight q := by
  unfold Sweep.gate
  simp only [show (a*q).Coprime d ↔ a.Coprime d from Nat.coprime_mul_iff_left.trans (and_iff_left hd),
    show a.Coprime (d*q) ↔ a.Coprime d ∧ a.Coprime q from Nat.coprime_mul_iff_right]
  by_cases h : a.Coprime d
  · by_cases hf : a.Coprime q
    · rw [ite_eq_left h,ite_eq_left (And.intro h hf)]
      by_cases h6 : a.Coprime 6
      · exact Sweep.multiply ha hq.pos h6 hc hf
      · simp [coprimeWeight,Nat.coprime_mul_iff_left,h6]
    · simp [hf,Multi.repeated_zero hq (by
        by_contra hn
        exact hf (hq.coprime_iff_not_dvd.mpr hn).symm : q ∣ a)]
  · simp [h]

theorem scaled (b r a : ℕ) {q : ℕ} (hq : 0 < q) :
    shape b r (a*q) = shape b (q*r) a / q := by
  have ht : (0:ℝ) < q := by exact_mod_cast hq
  unfold shape
  push_cast
  rw [← max_div_div_right (by positivity : (0:ℝ) ≤ q),zero_div]
  congr 1
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp


theorem step (b : ℕ) {r d q : ℕ} (hr : 0 < r) (hq : q.Prime) (hc : q.Coprime 6)
    (hd : q.Coprime d) :
    C (d*q) b r = C d b r + Mass.attenuation q * C (d*q) b (q*r) := by
  have he : C (d*q) b r =
      ∑ a ∈ (slots b r).filter (fun a => ¬ q ∣ a), Sweep.gate d a * shape b r a := by
    rw [C,sum_filter]
    refine sum_congr rfl fun a _ => ?_
    simp only [show (¬ q ∣ a) ↔ a.Coprime q from hq.coprime_iff_not_dvd.symm.trans Nat.coprime_comm]
    simp only [Sweep.gate,Nat.coprime_mul_iff_right]
    split_ifs <;> simp_all
  have hw : coprimeWeight q = -(q:ℝ)/(q+1) := by
    unfold coprimeWeight
    rw [ite_eq_left ⟨hq.pos,hc⟩,moebius_apply_prime hq,hq.primeFactors,prod_singleton]
    push_cast
    ring
  have hh : C d b r - C (d*q) b r = -(Mass.attenuation q) * C (d*q) b (q*r) := by
    rw [he,C,← sum_filter_add_sum_filter_not (slots b r) (fun a => q ∣ a),
      add_sub_cancel_right,lift_slots b hr hq.pos,
      sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hq.pos e),C,mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [gate_mul hq hc hd (mem_Ico.mp (mem_filter.mp ha).1).1,scaled b r a hq.pos,hw]
    unfold Mass.attenuation
    have := hq.pos
    field_simp

  linarith

def recover (q : ℕ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k+1, r => f r + Mass.attenuation q * recover q f k (q*r)

theorem reconstruct (b : ℕ) {d q : ℕ} (hq : q.Prime) (hc : q.Coprime 6)
    (hd : q.Coprime d) (k r : ℕ) (hr : 0 < r) (hk : b ≤ r+k) :
    recover q (C d b) k r = C (d*q) b r := by
  induction k generalizing r with
  | zero => rw [recover,empty _ (by omega : b ≤ r)]
  | succ k ih =>
    have ht := Nat.mul_le_mul_right r hq.two_le
    rw [recover,ih _ (Nat.mul_pos hq.pos hr) (by omega),← step b hr hq hc hd]

theorem nonneg_recovery (q : ℕ) (f : ℕ → ℝ) (hf : ∀ r, 0 ≤ f r) (k r : ℕ) :
    0 ≤ recover q f k r := by
  induction k generalizing r with
  | zero => simp [recover]
  | succ k ih =>
    rw [recover]
    exact add_nonneg (hf _) (mul_nonneg (by unfold Mass.attenuation; positivity) (ih _))

theorem stability {q : ℕ} (hq : 0 < q) (f g : ℕ → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h : ∀ r, |f r - g r| ≤ E) (k r : ℕ) :
    |recover q f k r - recover q g k r| ≤ (1+1/(q:ℝ))*E := by
  induction k generalizing r with
  | zero => simp only [recover,sub_self,abs_zero]; positivity
  | succ k ih =>
    rw [recover,recover,add_sub_add_comm,← mul_sub]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (show 0 < Mass.attenuation q by unfold Mass.attenuation; positivity)]
    apply (add_le_add (h r) (mul_le_mul_of_nonneg_left (ih (q*r))
      (by unfold Mass.attenuation; positivity : 0 ≤ Mass.attenuation q))).trans
    apply le_of_eq
    unfold Mass.attenuation
    field_simp


def ready : List ℕ → Prop
  | [] => True
  | q::qs => q.Prime ∧ q.Coprime 6 ∧ q.Coprime qs.prod ∧ ready qs

def readout (b : ℕ) (f : ℕ → ℝ) : List ℕ → ℕ → ℝ
  | [] => f
  | q::qs => recover q (readout b f qs) b

theorem agree {q : ℕ} (hq : 0 < q) (f g : ℕ → ℝ)
    (h : ∀ r, 0 < r → f r = g r) (k r : ℕ) (hr : 0 < r) :
    recover q f k r = recover q g k r := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => rw [recover,recover,h r hr,ih _ (Nat.mul_pos hq hr)]

theorem all_filters (b : ℕ) {qs : List ℕ} (h : ready qs) (r : ℕ) (hr : 0 < r) :
    readout b (C 1 b) qs r = C qs.prod b r := by
  induction qs generalizing r with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨hq,hc,hd,ht⟩ := h
    rw [readout,agree hq.pos _ _ (ih ht) b r hr,List.prod_cons,mul_comm q,
      reconstruct b hq hc hd b r hr (by omega)]

theorem anchor_recovery (b : ℕ) {qs : List ℕ} (h : ready qs) :
    readout b (C 1 b) qs 1 = Sweep.core qs.prod b := by
  rw [all_filters b h 1 (by decide),at_anchor]

def price (qs : List ℕ) := (qs.map (fun q : ℕ => 1+1/(q:ℝ))).prod

theorem all_stable (b : ℕ) (f g : ℕ → ℝ) (E : ℝ) (_he : 0 ≤ E)
    (h : ∀ r, |f r - g r| ≤ E) {qs : List ℕ} (hv : ready qs) (r : ℕ) :
    |readout b f qs r - readout b g qs r| ≤ price qs * E := by
  induction qs generalizing r with
  | nil => simpa [readout,price] using h r
  | cons q qs ih =>
    obtain ⟨hq,_,_,ht⟩ := hv
    have hn := (abs_nonneg _).trans (ih ht 1)
    rw [readout,readout,price,List.map_cons,List.prod_cons,mul_assoc]
    exact stability hq.pos _ _ _ hn (ih ht) b r

theorem price_identity (qs : List ℕ) (hv : ready qs) :
    (qs.map Mass.attenuation).prod * price qs = 1/(qs.prod:ℝ) := by
  induction qs with
  | nil => simp [price]
  | cons q qs ih =>
    obtain ⟨hq,_,_,ht⟩ := hv
    rw [show price (q::qs) = (1+1/(q:ℝ))*price qs by simp [price],
      List.map_cons,List.prod_cons,mul_mul_mul_comm,ih ht,List.prod_cons,Nat.cast_mul]
    have h := hq.pos
    have hu : Mass.attenuation q * (1+1/(q:ℝ)) = 1/(q:ℝ) := by
      unfold Mass.attenuation
      field_simp

    rw [hu,div_mul_div_comm,one_mul]

theorem block_error (b : ℕ) (g : ℕ → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h : ∀ r, |C 1 b r - g r| ≤ E) {qs : List ℕ} (hv : ready qs) :
    |(qs.map Mass.attenuation).prod * (Sweep.core qs.prod b - readout b g qs 1)| ≤
      E/(qs.prod:ℝ) := by
  rw [abs_mul,abs_of_pos (Mass.positive_attenuation qs),← anchor_recovery b hv]
  apply (mul_le_mul_of_nonneg_left (all_stable b _ _ E he h hv 1)
    (Mass.positive_attenuation qs).le).trans
  rw [← mul_assoc,price_identity qs hv,one_div,inv_mul_eq_div]

theorem positive_filters (b : ℕ) (f : ℕ → ℝ) (h : ∀ r, 0 ≤ f r)
    (qs : List ℕ) (r : ℕ) : 0 ≤ readout b f qs r := by
  induction qs generalizing r with
  | nil => exact h r
  | cons q qs ih => exact nonneg_recovery q _ ih b r

theorem aggregate_error (X : ℕ) (S : ℕ → Finset ℕ) (Q : ℕ → List ℕ)
    (B : ℕ → ℕ → ℕ) (g : ℕ → ℕ → ℕ → ℝ) (w : ℕ → ℕ → ℝ)
    (h : ∀ j ∈ Icc 1 X, ∀ p ∈ S j,
      p ∈ Icc 1 (X/j) ∧ (Q j).prod = j ∧ ready (Q j) ∧ |w j p| ≤ 1 ∧
      ∀ r, |C 1 (B j p) r - g j p r| ≤ 3/Real.sqrt p) :
    (∑ j ∈ Icc 1 X, ∑ p ∈ S j, |w j p * ((List.map Mass.attenuation (Q j)).prod *
      (Sweep.core j (B j p) - readout (B j p) (g j p) (Q j) 1))|) ≤ 24*Real.sqrt X := by
  apply le_trans _ (Mass.total_price X)
  refine sum_le_sum fun j hj => ?_
  have hs : S j ⊆ Icc 1 (X/j) := fun p hp => (h j hj p hp).1
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ =>
    show (0:ℝ) ≤ 3/((j:ℝ)*Real.sqrt p) by positivity))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨_,he,hv,hw,ha⟩ := h j hj p hp
  rw [abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) hw).trans
  have ht := block_error (B j p) (g j p) (3/Real.sqrt p) (by positivity) ha hv
  rw [he] at ht
  apply ht.trans
  exact le_of_eq (by ring)

end
end AtlasPairs.SupercharUnconditional.FixedHeight.Cores
