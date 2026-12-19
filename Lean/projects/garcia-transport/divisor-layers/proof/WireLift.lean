import TwoWire
namespace AtlasPairs.SupercharUnconditional.FixedHeight
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

theorem weight_lift {a q : ℕ} (ha : 0 < a) (haq : a < q)
    (hq : q.Prime) (hc : q.Coprime 6) (h6 : a.Coprime 6) :
    coprimeWeight (a*q) = coprimeWeight a * coprimeWeight q := by
  have h : a.Coprime q := (hq.coprime_iff_not_dvd.mpr
    (fun hd => haq.not_ge (Nat.le_of_dvd ha hd))).symm
  unfold coprimeWeight
  rw [ite_eq_left ⟨Nat.mul_pos ha hq.pos,Nat.coprime_mul_iff_left.mpr ⟨h6,hc⟩⟩,
      ite_eq_left ⟨ha,h6⟩,ite_eq_left ⟨hq.pos,hc⟩,
      isMultiplicative_moebius.map_mul_of_coprime h, h.primeFactors_mul,
      prod_union (Nat.Coprime.disjoint_primeFactors h)]
  push_cast
  ring

theorem removed_image {p q : ℕ} (hp : 0 < p) (hpq : p < q)
    (hq : q.Prime) (hc : q.Coprime 6) :
    removed p q = (allowed p p).image (fun a => a*q) := by
  have hqp := hq.coprime_iff_not_dvd.mpr (fun hd => hpq.not_ge (Nat.le_of_dvd hp hd))
  have iffmem (a : ℕ) : a*q ∈ removed p q ↔ a ∈ allowed p p := by
    have hu : 1 ≤ a*q ↔ 1 ≤ a := by
      change 0 < a*q ↔ 0 < a
      simp [Nat.mul_pos_iff_of_pos_right hq.pos]
    simp only [removed,allowed,mem_filter,mem_Ico,hu,Nat.mul_lt_mul_right hq.pos,
      ← mul_assoc 2 a q,Nat.coprime_mul_iff_left,dvd_mul_left]
    tauto
  ext b
  constructor
  · intro hb
    obtain ⟨a,ha⟩ := (mem_filter.mp hb).2
    rw [mul_comm] at ha
    exact mem_image.mpr ⟨a,(iffmem a).mp (ha ▸ hb),ha.symm⟩
  · intro hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact (iffmem a).mpr ha

theorem exact_lift {p q : ℕ} (hp : 0 < p) (hpq : p < q)
    (hq : q.Prime) (hc : q.Coprime 6) :
    wire (p*q) p - wire (p*q) (p*q) = (coprimeWeight q ^ 2 / q) * wire p p := by
  rw [prime_split_wire hq,removed_image hp hpq hq hc,
    sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq.pos h)]
  unfold wire
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro a ha
  obtain ⟨hi,_,_,h6⟩ := mem_filter.mp ha
  obtain ⟨ha1,ha2⟩ := mem_Ico.mp hi
  obtain ⟨ha6,hp6⟩ := Nat.coprime_mul_iff_left.mp h6
  unfold edge
  rw [weight_lift ha1 (ha2.trans hpq) hq hc ha6,weight_lift hp hpq hq hc hp6]
  push_cast
  have hq' := hq.pos
  field_simp


theorem lift_factor {q : ℕ} (hq : q.Prime) (hc : q.Coprime 6) :
    coprimeWeight q ^ 2 / q = (q:ℝ) / (q+1)^2 := by
  unfold coprimeWeight
  rw [ite_eq_left ⟨hq.pos,hc⟩,moebius_apply_prime hq,hq.primeFactors,prod_singleton]
  push_cast
  have h := hq.pos
  field_simp


theorem lift_interval {a b q : ℕ} (hab : a ≤ b) (hbq : b < q)
    (hq : q.Prime) (hc : q.Coprime 6) :
    (∑ i ∈ Ico a b, (wire ((i+1)*q) (i+1) - wire ((i+1)*q) ((i+1)*q))) =
      (coprimeWeight q ^ 2 / q) * (total b - total a) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [sum_Ico_succ_top h,ih (by omega),exact_lift (by omega) hbq hq hc,← step_wire]
    ring

end
end AtlasPairs.SupercharUnconditional.FixedHeight


