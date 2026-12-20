import Fresh
namespace AtlasPairs.SupercharUnconditional.FixedHeight.Sweep
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section
variable (d : ℕ)

def gate (d a : ℕ) : ℝ := if a.Coprime d then coprimeWeight a else 0

theorem gate_cap (a : ℕ) : |gate d a| ≤ 1 := by
  unfold gate; split_ifs; exact weight_cap a; norm_num

def tooth (d n a : ℕ) : ℝ := gate d a * max (2/(n:ℝ) - 1/(a:ℝ)) 0

def core (d n : ℕ) : ℝ := ∑ a ∈ Ico 1 n, tooth d n a

theorem unfold_core {n : ℕ} (hc : n.Coprime 6) :
    wire n d = coprimeWeight n * core d n := by
  unfold wire allowed core
  rw [sum_filter,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨ha,hn⟩ := mem_Ico.mp ha
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  have ht : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold tooth
  by_cases h1 : a.Coprime d
  case neg => simp [gate,h1]
  rw [gate,ite_eq_left h1]
  split_ifs with he
  · have hs : 1/(a:ℝ) ≤ 2/n := (div_le_div_iff₀ hp ht).mpr (by
      rw [one_mul]; exact_mod_cast he.1.le)
    rw [max_eq_left (sub_nonneg.mpr hs)]
    unfold edge
    ring
  · by_cases h : a.Coprime 6
    · have hl : 2*a ≤ n := le_of_not_gt fun hlt => he ⟨hlt,h1,Nat.coprime_mul_iff_left.mpr ⟨h,hc⟩⟩
      have hs : 2/(n:ℝ) ≤ 1/a := (div_le_div_iff₀ ht hp).mpr (by
        rw [one_mul]; exact_mod_cast hl)
      rw [max_eq_right (sub_nonpos.mpr hs)]
      ring
    · have hz : coprimeWeight a = 0 := ite_eq_right (fun hh => h hh.2)
      rw [hz]; ring

theorem tooth_cap {n a : ℕ} (ha : a ∈ Ico 1 n) : |tooth d n a| ≤ 1/(n:ℝ) := by
  obtain ⟨ha,hn⟩ := mem_Ico.mp ha
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  have ht : (a:ℝ) < n := by exact_mod_cast hn
  rw [tooth,abs_mul,abs_of_nonneg (le_max_right (2/(n:ℝ)-1/a) 0)]
  apply (mul_le_of_le_one_left (le_max_right _ _) (gate_cap d a)).trans
  exact max_le (by rw [show (2:ℝ)/n = 1/n+1/n by ring]; linarith [one_div_le_one_div_of_le hp ht.le]) (by positivity)

theorem core_cap {n : ℕ} (hn : 0 < n) : |core d n| ≤ 1 := by
  unfold core
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun _ ha => tooth_cap d ha).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
  apply (mul_le_mul_of_nonneg_right (show ((n-1:ℕ):ℝ) ≤ n by exact_mod_cast Nat.sub_le n 1)
    (by positivity : 0 ≤ 1/(n:ℝ))).trans
  exact le_of_eq (by field_simp)

theorem core_move {n m : ℕ} (hn : 0 < n) (h : n ≤ m) :
    |core d m - core d n| ≤ 3*((m:ℝ)-n)/m := by
  have hm := hn.trans_le h
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have ht : (n:ℝ) ≤ m := by exact_mod_cast h
  have he : 0 ≤ 2/(n:ℝ)-2/m := by exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) hp ht)
  have hu (a : ℕ) : |tooth d m a - tooth d n a| ≤ 2/(n:ℝ)-2/m := by
    rw [tooth,tooth,← mul_sub,abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (gate_cap d a)).trans
    rw [abs_le]
    constructor <;> simp only [max_def] <;> split_ifs <;> linarith
  unfold core
  rw [← sum_Ico_consecutive (f:=tooth d m) (show 1 ≤ n from hn) h,
    add_sub_right_comm,← sum_sub_distrib]
  apply (abs_add_le _ _).trans
  have hs := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=Ico 1 n) fun a _ => hu a)
  have hx := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=Ico n m)
    fun a ha => tooth_cap d (n:=m) (a:=a) (mem_Ico.mpr ⟨hn.trans_le (mem_Ico.mp ha).1,(mem_Ico.mp ha).2⟩))
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico] at hs hx
  rw [Nat.cast_sub h] at hx
  have hd := mul_le_mul_of_nonneg_right (show ((n-1:ℕ):ℝ) ≤ n by exact_mod_cast Nat.sub_le n 1) he
  apply (add_le_add (hs.trans hd) hx).trans
  exact le_of_eq (by field_simp; ring)

theorem sieve_cost {p q : ℕ} (hp : p.Prime) (hq : 0 < q) :
    |wire (p*q) d - wire (p*q) (d*p)| ≤ 1/(p:ℝ) := by
  rw [mul_comm p q]
  have he : allowed (q*p) (d*p) = (allowed (q*p) d).filter (fun a => ¬ p ∣ a) := by
    ext a
    simp only [allowed,mem_filter,Nat.coprime_mul_iff_right]
    rw [show a.Coprime p ↔ ¬ p ∣ a from Nat.coprime_comm.trans hp.coprime_iff_not_dvd]
    tauto
  unfold wire
  rw [he,sub_eq_iff_eq_add.mpr (Finset.sum_filter_add_sum_filter_not _ _ _).symm]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun a ha => edge_cap (mem_filter.mp ha).1).trans
  have sub : (allowed (q*p) d).filter (fun a => p ∣ a) ⊆ (range q).image (fun i => i*p) := by
    intro a ha
    obtain ⟨ha,hd⟩ := mem_filter.mp ha
    obtain ⟨i,rfl⟩ := hd
    have hi := (mem_Ico.mp (mem_filter.mp ha).1).2
    rw [mul_comm p] at hi
    exact mem_image.mpr ⟨i,mem_range.mpr ((Nat.mul_lt_mul_right hp.pos).mp hi),mul_comm _ _⟩
  have hc := (card_le_card sub).trans (card_image_le.trans (card_range q).le)
  rw [sum_const,nsmul_eq_mul]
  have := hp.pos
  apply (mul_le_mul_of_nonneg_right (show (((allowed (q*p) d).filter (fun a => p ∣ a)).card:ℝ) ≤ q by exact_mod_cast hc)
    (by positivity : 0 ≤ 1/((q*p:ℕ):ℝ))).trans
  exact le_of_eq (by push_cast; field_simp)


theorem multiply {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (h6 : u.Coprime 6) (k6 : v.Coprime 6) (h : u.Coprime v) :
    coprimeWeight (u*v) = coprimeWeight u * coprimeWeight v := by
  unfold coprimeWeight
  rw [ite_eq_left ⟨Nat.mul_pos hu hv,Nat.coprime_mul_iff_left.mpr ⟨h6,k6⟩⟩,
      ite_eq_left ⟨hu,h6⟩,ite_eq_left ⟨hv,k6⟩,
      isMultiplicative_moebius.map_mul_of_coprime h,h.primeFactors_mul,
      prod_union (Nat.Coprime.disjoint_primeFactors h)]
  push_cast
  ring

theorem drift {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    |core d m - core d n| ≤ 3*|(m:ℝ)-n|/max (n:ℝ) m := by
  rcases le_total n m with l|l
  · have le : (n:ℝ) ≤ m := by exact_mod_cast l
    rw [max_eq_right le,abs_of_nonneg (sub_nonneg.mpr le)]
    exact core_move d hn l
  · have le : (m:ℝ) ≤ n := by exact_mod_cast l
    rw [max_eq_left le,abs_sub_comm,abs_sub_comm (m:ℝ),abs_of_nonneg (sub_nonneg.mpr le)]
    exact core_move d hm l

structure Swap where
  base : ℕ
  r : ℕ
  p : ℕ
  q : ℕ
  pos : 0 < base
  hr : r.Prime
  hp : p.Prime
  hq : q.Prime
  cr : r.Coprime 6
  cp : p.Coprime 6
  cq : q.Coprime 6
  cd : base.Coprime 6
  free : base.Coprime p
  left : base < r
  right : base*p < q


def lo (e : Swap) := e.base*e.r
def hi (e : Swap) := e.base*e.p*e.q
def price (e : Swap) : ℝ :=
  3*|((hi e):ℝ)-(lo e)|/max ((lo e):ℝ) (hi e) + 1/e.r + 3/e.p
def mass (e : Swap) := wire (lo e) e.base + wire (hi e) (e.base*e.p)

theorem lift_price (e : Swap) : |mass e| ≤ price e := by
  obtain ⟨d,r,p,q,hd,hr,hp,hq,cr,cp,cq,cd,free,hl,hu⟩ := e
  simp only [price,mass,hi,lo]
  have h := lt_of_le_of_lt (Nat.le_mul_of_pos_left p hd) hu
  have nd := Nat.mul_pos hd hr.pos
  have dp := Nat.mul_pos hd hp.pos
  have dc := Nat.coprime_mul_iff_left.mpr ⟨cd,cp⟩
  have hn := Nat.coprime_mul_iff_left.mpr ⟨cd,cr⟩
  have hm := Nat.coprime_mul_iff_left.mpr ⟨dc,cq⟩
  have hw : |coprimeWeight (d*r) + coprimeWeight (d*p*q)| ≤ 1/(r:ℝ)+2/p := by
    rw [weight_lift hd hl hr cr cd,weight_lift dp hu hq cq dc,
        multiply hd hp.pos cd cp free,mul_assoc,← mul_add,abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (weight_cap d)).trans
    rw [← weight_lift hp.pos h hq cq cp]
    exact pair_weights hr hp hq h cr cp cq
  have h1 := sieve_cost d hp (Nat.mul_pos hd hq.pos)
  rw [show p*(d*q) = d*p*q by ring,abs_sub_comm] at h1
  have h2 := (mul_le_of_le_one_right (abs_nonneg _) (core_cap d nd)).trans hw
  have h3 := (mul_le_of_le_one_left (abs_nonneg _) (weight_cap (d*p*q))).trans
    (drift d nd (Nat.mul_pos dp hq.pos))
  rw [← abs_mul] at h2 h3
  have he : wire (d*r) d + wire (d*p*q) (d*p) =
      (coprimeWeight (d*r)+coprimeWeight (d*p*q))*core d (d*r) +
      coprimeWeight (d*p*q)*(core d (d*p*q)-core d (d*r)) +
      (wire (d*p*q) (d*p)-wire (d*p*q) d) := by
    rw [unfold_core d hn,unfold_core d hm]; ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add h2 h3)) h1).trans
  exact le_of_eq (by ring)

theorem batch_bound (passes : List (List Swap)) (t : ℝ)
    (cap : (passes.flatten.map price).sum ≤ 19*t) :
    (passes.flatten.map fun e => |mass e|).sum ≤ 19*t := by
  apply le_trans _ cap
  generalize passes.flatten = es
  induction es with
  | nil => exact le_rfl
  | cons e es ih => simp only [List.map_cons,List.sum_cons]; exact add_le_add (lift_price e) ih

theorem imbalance (odd even count : ℕ) (a : count ≤ odd) (b : count ≤ even) :
    max (odd-even) (even-odd) ≤ (odd-count)+(even-count) := by omega


def locked (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p^2 ≤ n

theorem locked_excluded {n : ℕ} (h : locked n) (e : Swap) :
    lo e ≠ n ∧ hi e ≠ n := by
  constructor
  · rintro rfl
    have he := h e.r e.hr (dvd_mul_left _ _)
    rw [sq] at he
    exact (Nat.mul_lt_mul_of_pos_right e.left e.hr.pos).not_ge he
  · rintro rfl
    have he := h e.q e.hq (dvd_mul_left _ _)
    rw [sq] at he
    exact (Nat.mul_lt_mul_of_pos_right e.right e.hq.pos).not_ge he

theorem flip (e : Swap) : μ (lo e) + μ (hi e) = 0 := by
  have h1 := (e.hr.coprime_iff_not_dvd.mpr (fun h =>
    e.left.not_ge (Nat.le_of_dvd e.pos h))).symm
  have h2 := (e.hq.coprime_iff_not_dvd.mpr (fun h =>
    e.right.not_ge (Nat.le_of_dvd (Nat.mul_pos e.pos e.hp.pos) h))).symm
  rw [lo,hi,isMultiplicative_moebius.map_mul_of_coprime h1,
    isMultiplicative_moebius.map_mul_of_coprime h2,
    isMultiplicative_moebius.map_mul_of_coprime e.free,
    moebius_apply_prime e.hr,moebius_apply_prime e.hp,moebius_apply_prime e.hq]
  ring

theorem unavoidable (odd even blockedOdd blockedEven count : ℕ)
    (a : count+blockedOdd ≤ odd) (b : count+blockedEven ≤ even) :
    blockedOdd + blockedEven +
      max ((odd-blockedOdd)-(even-blockedEven)) ((even-blockedEven)-(odd-blockedOdd))
      ≤ (odd-count)+(even-count) := by omega

theorem forced_block {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ a*b) : locked (a*b*c) := by
  intro p hp hd
  have h : p ≤ c := by
    rw [hp.dvd_mul,hp.dvd_mul] at hd
    rcases hd with (h|h)|h
    · exact (Nat.le_of_dvd ha.pos h).trans (h1.trans h2)
    · exact (Nat.le_of_dvd hb.pos h).trans h2
    · exact Nat.le_of_dvd hc.pos h
  rw [sq]
  exact Nat.mul_le_mul (h.trans h3) h

theorem example_block : locked 20677 := by
  exact forced_block (a:=23) (b:=29) (c:=31) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

end
end AtlasPairs.SupercharUnconditional.FixedHeight.Sweep
