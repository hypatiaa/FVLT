import Orders
namespace AtlasPairs.SupercharUnconditional.FixedHeight
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

def tooth (n a : ℕ) : ℝ :=
  coprimeWeight a * max (2/(n:ℝ) - 1/(a:ℝ)) 0

def core (n : ℕ) : ℝ := ∑ a ∈ Ico 1 n, tooth n a

theorem unfold_core {n : ℕ} (hc : n.Coprime 6) :
    wire n 1 = coprimeWeight n * core n := by
  unfold wire allowed core
  rw [sum_filter,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨ha,hn⟩ := mem_Ico.mp ha
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  have ht : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : a.Coprime 1 := by simp [Nat.Coprime]
  unfold tooth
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

theorem tooth_cap {n a : ℕ} (ha : a ∈ Ico 1 n) : |tooth n a| ≤ 1/(n:ℝ) := by
  obtain ⟨ha,hn⟩ := mem_Ico.mp ha
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  have ht : (a:ℝ) < n := by exact_mod_cast hn
  rw [tooth,abs_mul,abs_of_nonneg (le_max_right (2/(n:ℝ)-1/a) 0)]
  apply (mul_le_of_le_one_left (le_max_right _ _) (weight_cap a)).trans
  exact max_le (by rw [show (2:ℝ)/n = 1/n+1/n by ring]; linarith [one_div_le_one_div_of_le hp ht.le]) (by positivity)

theorem core_cap {n : ℕ} (hn : 0 < n) : |core n| ≤ 1 := by
  unfold core
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun _ ha => tooth_cap ha).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
  apply (mul_le_mul_of_nonneg_right (show ((n-1:ℕ):ℝ) ≤ n by exact_mod_cast Nat.sub_le n 1)
    (by positivity : 0 ≤ 1/(n:ℝ))).trans
  exact le_of_eq (by field_simp)

theorem core_move {n m : ℕ} (hn : 0 < n) (h : n ≤ m) :
    |core m - core n| ≤ 3*((m:ℝ)-n)/m := by
  have hm := hn.trans_le h
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have ht : (n:ℝ) ≤ m := by exact_mod_cast h
  have he : 0 ≤ 2/(n:ℝ)-2/m := by exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) hp ht)
  have hu (a : ℕ) : |tooth m a - tooth n a| ≤ 2/(n:ℝ)-2/m := by
    rw [tooth,tooth,← mul_sub,abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (weight_cap a)).trans
    rw [abs_le]
    constructor <;> simp only [max_def] <;> split_ifs <;> linarith
  unfold core
  rw [← sum_Ico_consecutive (f:=tooth m) (show 1 ≤ n from hn) h,
    add_sub_right_comm,← sum_sub_distrib]
  apply (abs_add_le _ _).trans
  have hs := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=Ico 1 n) fun a _ => hu a)
  have hx := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=Ico n m)
    fun a ha => tooth_cap (n:=m) (a:=a) (mem_Ico.mpr ⟨hn.trans_le (mem_Ico.mp ha).1,(mem_Ico.mp ha).2⟩))
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico] at hs hx
  rw [Nat.cast_sub h] at hx
  have hd := mul_le_mul_of_nonneg_right (show ((n-1:ℕ):ℝ) ≤ n by exact_mod_cast Nat.sub_le n 1) he
  apply (add_le_add (hs.trans hd) hx).trans
  exact le_of_eq (by field_simp; ring)

theorem sieve_cost {p q : ℕ} (hp : p.Prime) (hq : 0 < q) :
    |wire (p*q) 1 - wire (p*q) p| ≤ 1/(p:ℝ) := by
  rw [mul_comm p q]
  have he : allowed (q*p) p = (allowed (q*p) 1).filter (fun a => ¬ p ∣ a) := by
    ext a
    have h1 : a.Coprime 1 := by simp [Nat.Coprime]
    simp only [allowed,mem_filter]
    rw [show a.Coprime p ↔ ¬ p ∣ a from Nat.coprime_comm.trans hp.coprime_iff_not_dvd]
    tauto
  unfold wire
  rw [he,sub_eq_iff_eq_add.mpr (Finset.sum_filter_add_sum_filter_not _ _ _).symm]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun a ha => edge_cap (mem_filter.mp ha).1).trans
  have sub : (allowed (q*p) 1).filter (fun a => p ∣ a) ⊆ (range q).image (fun i => i*p) := by
    intro a ha
    obtain ⟨ha,hd⟩ := mem_filter.mp ha
    obtain ⟨i,rfl⟩ := hd
    have hi := (mem_Ico.mp (mem_filter.mp ha).1).2
    rw [mul_comm p] at hi
    exact mem_image.mpr ⟨i,mem_range.mpr ((Nat.mul_lt_mul_right hp.pos).mp hi),mul_comm _ _⟩
  have hc := (card_le_card sub).trans (card_image_le.trans (card_range q).le)
  rw [sum_const,nsmul_eq_mul]
  have := hp.pos
  apply (mul_le_mul_of_nonneg_right (show (((allowed (q*p) 1).filter (fun a => p ∣ a)).card:ℝ) ≤ q by exact_mod_cast hc)
    (by positivity : 0 ≤ 1/((q*p:ℕ):ℝ))).trans
  exact le_of_eq (by push_cast; field_simp)

theorem prime_weight {n : ℕ} (h : n.Prime) (hc : n.Coprime 6) :
    coprimeWeight n = -((n:ℝ)/(n+1)) := by
  unfold coprimeWeight
  rw [ite_eq_left ⟨h.pos,hc⟩,moebius_apply_prime h,h.primeFactors,prod_singleton]
  push_cast
  ring

theorem pair_weights {n p q : ℕ} (hn : n.Prime) (hp : p.Prime) (hq : q.Prime)
    (h : p < q) (cn : n.Coprime 6) (cp : p.Coprime 6) (cq : q.Coprime 6) :
    |coprimeWeight n + coprimeWeight (p*q)| ≤ 1/(n:ℝ)+2/p := by
  rw [weight_lift hp.pos h hq cq cp,prime_weight hn cn,prime_weight hp cp,prime_weight hq cq]
  have a : (0:ℝ) < n := by exact_mod_cast hn.pos
  have b : (0:ℝ) < p := by exact_mod_cast hp.pos
  have c : (p:ℝ) < q := by exact_mod_cast h
  have d : (0:ℝ) < q := b.trans c
  have one (x : ℝ) (hx : 0 < x) : x/(x+1) ≤ 1 := by apply (div_le_one (by positivity)).mpr; linarith
  have two (x : ℝ) (hx : 0 < x) : 1-x/(x+1) ≤ 1/x := by field_simp; linarith
  have e := one p b
  have f := one q d
  have g := mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr f)
  have k := (mul_le_of_le_one_left (by positivity : 0 ≤ (q:ℝ)/(q+1)) e).trans f
  rw [neg_mul_neg,abs_le]
  constructor
  · linarith [one n a,two p b,two q d,one_div_le_one_div_of_le b c.le,show (0:ℝ) ≤ 1/n by positivity,
      show (2:ℝ)/p = 1/p+1/p by ring]
  · linarith [two n a,show (0:ℝ) ≤ 2/p by positivity]

theorem fresh_pair {n p q : ℕ} (hn : n.Prime) (hp : p.Prime) (hq : q.Prime)
    (h : p < q) (cn : n.Coprime 6) (cp : p.Coprime 6) (cq : q.Coprime 6) :
    |wire n 1 + wire (p*q) p| ≤
    3*|(p:ℝ)*q-n|/max (n:ℝ) (p*q) + 1/n + 3/p := by
  have hm := Nat.mul_pos hp.pos hq.pos
  have hd : |core (p*q) - core n| ≤ 3*|(p:ℝ)*q-n|/max (n:ℝ) (p*q) := by
    rcases le_total n (p*q) with l|l
    · have le : (n:ℝ) ≤ (p:ℝ)*q := by exact_mod_cast l
      rw [max_eq_right le,abs_of_nonneg (sub_nonneg.mpr le)]
      exact_mod_cast core_move hn.pos l
    · have le : (p:ℝ)*q ≤ n := by exact_mod_cast l
      rw [max_eq_left le,abs_sub_comm,abs_sub_comm ((p:ℝ)*q),abs_of_nonneg (sub_nonneg.mpr le)]
      exact_mod_cast core_move hm l
  have h1 := sieve_cost hp hq.pos
  have h2 := (mul_le_of_le_one_right (abs_nonneg (coprimeWeight n + coprimeWeight (p*q)))
    (core_cap hn.pos)).trans (pair_weights hn hp hq h cn cp cq)
  have h3 := (mul_le_of_le_one_left (abs_nonneg _) (weight_cap (p*q))).trans hd
  rw [← abs_mul] at h2 h3
  rw [abs_sub_comm] at h1
  have he : wire n 1 + wire (p*q) p =
      (coprimeWeight n + coprimeWeight (p*q))*core n +
      coprimeWeight (p*q)*(core (p*q)-core n) + (wire (p*q) p - wire (p*q) 1) := by
    rw [unfold_core cn,unfold_core (Nat.coprime_mul_iff_left.mpr ⟨cp,cq⟩)]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add h2 h3)) h1).trans
  exact le_of_eq (by ring)

theorem distinct_orders {X y n p q : ℕ} (hn : n.Prime) (hp : p.Prime) (hq : q.Prime)
    (h : p < q) (cn : n.Coprime 6) (cp : p.Coprime 6) (cq : q.Coprime 6)
    (hnX : n ∈ Ioc (X/2) X) (hmX : p*q ∈ Ioc (X/2) X)
    (yn : n.Coprime y.factorial) (ym : (p*q).Coprime y.factorial) :
    n ≠ p*q ∧ bandOrder X y n = -1 ∧ bandOrder X y (p*q) = 1 := by
  have co : p.Coprime q := (hq.coprime_iff_not_dvd.mpr
    (fun hd => h.not_ge (Nat.le_of_dvd hp.pos hd))).symm
  rw [singleton_order hnX cn yn,singleton_order hmX (Nat.coprime_mul_iff_left.mpr ⟨cp,cq⟩) ym,
    isMultiplicative_moebius.map_mul_of_coprime co,moebius_apply_prime hn,moebius_apply_prime hp,
    moebius_apply_prime hq]
  have ne : n ≠ p*q := by
    intro he
    have := (Nat.dvd_prime hn).mp (show p ∣ n by rw [he]; exact dvd_mul_right _ _)
    rcases this with e|e
    · exact hp.ne_one e
    · have := Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
      rw [mul_one] at this
      omega
  exact ⟨ne,rfl,by norm_num⟩

structure NearPair (t : ℝ) (n p q : ℕ) : Prop where
  primeN : n.Prime
  primeP : p.Prime
  primeQ : q.Prime
  lt : p < q
  goodN : n.Coprime 6
  goodP : p.Coprime 6
  goodQ : q.Coprime 6
  lower : t^2 ≤ 2*n
  gap : |(p:ℝ)*q-n| ≤ t
  balance : t ≤ 4*p

theorem near_bound {t : ℝ} {n p q : ℕ} (ht : 2 ≤ t) (u : NearPair t n p q) :
    |wire n 1 + wire (p*q) p| ≤ 19/t := by
  apply (fresh_pair u.primeN u.primeP u.primeQ u.lt u.goodN u.goodP u.goodQ).trans
  have hn : (0:ℝ) < n := by exact_mod_cast u.primeN.pos
  have hp : (0:ℝ) < p := by exact_mod_cast u.primeP.pos
  have ht' : 0 < t := by linarith
  have a : 3*|(p:ℝ)*q-n|/max (n:ℝ) (p*q) ≤ 6/t := by
    apply (div_le_div_iff₀ (lt_of_lt_of_le hn (le_max_left _ _)) ht').mpr
    nlinarith [u.lower,le_max_left (n:ℝ) ((p:ℝ)*q),mul_le_mul_of_nonneg_right u.gap ht'.le]
  have b : 1/(n:ℝ) ≤ 1/t := (div_le_div_iff₀ hn ht').mpr (by nlinarith [u.lower])
  have c : 3/(p:ℝ) ≤ 12/t := (div_le_div_iff₀ hp ht').mpr (by linarith [u.balance])
  exact (add_le_add (add_le_add a b) c).trans (le_of_eq (by ring))

theorem matched_budget {t : ℝ} (ht : 2 ≤ t) (S : Finset ℕ) (p q : ℕ → ℕ)
    (pairs : ∀ n ∈ S, NearPair t n (p n) (q n)) (size : (S.card:ℝ) ≤ t^2) :
    (∑ n ∈ S, |wire n 1 + wire (p n*q n) (p n)|) ≤ 19*t := by
  have h : 0 < t := by linarith
  apply (sum_le_sum fun n hn => near_bound ht (pairs n hn)).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right size (by positivity : 0 ≤ 19/t)).trans
  exact le_of_eq (by field_simp)

end
end AtlasPairs.SupercharUnconditional.FixedHeight
