import Charge
open Finset
namespace WindCap
noncomputable section
set_option maxHeartbeats 1200000

theorem packedSix (s : Finset ℕ) (a m : ℕ)
    (h : ∀ e ∈ s, a ≤ e ∧ e < a + 6*m ∧ Nat.Coprime e 6) :
    s.card ≤ 2*m := by
  let f := fun e : ℕ => ((e-a)/6, e%6)
  have sub : s.image f ⊆ (range m) ×ˢ ({1,5} : Finset ℕ) := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    obtain ⟨l,u,c⟩ := h e he
    have z : Nat.Coprime (e%6) 6 := by
      rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec 6 e, Nat.gcd_comm]
      exact c
    have r : e%6=1 ∨ e%6=5 := by
      generalize eq : e%6 = b at *
      have hb : b < 6 := eq ▸ Nat.mod_lt _ (by decide : 0 < 6)
      interval_cases b <;> first | decide | exact absurd z (by decide)
    simp only [f,mem_product,mem_range,mem_insert,mem_singleton]
    exact ⟨by omega,r⟩
  have inj : Set.InjOn f ↑s := by
    intro e he b hb eq
    have l := (h e he).1
    have k := (h b hb).1
    simp only [f,Prod.mk.injEq] at eq
    omega
  have bd := card_le_card sub
  rw [card_image_of_injOn inj,card_product,card_range] at bd
  simpa [Nat.mul_comm] using bd

theorem sixStart (x d n j m : ℕ) (hd : 0 < d) (hm : 2*m ≤ 2^j)
    (h : n ∈ layer x d j) :
    12*m < d ∧ d+6*m < ht x ∧ (n+1)*(6*m) < ht x := by
  let s := (S x d).filter (fun e => clock x d e = n)
  have t : ‖packet x d n‖ ≤ (s.card:ℝ) := by
    apply le_trans (norm_sum_le s _)
    simpa using sum_le_sum (s:=s) (fun e _ => unit x d e)
  have c : 2^j < s.card := by
    exact_mod_cast ((layers x d n j).mp h).2.2.1.trans_le t
  have ne := card_pos.mp (lt_trans (by positivity) c)
  have mem (e) (he : e ∈ s) : e ∈ Icc 1 (ht x) ∧ clock x d e = n ∧
      Nat.Coprime e 6 ∧ d < e := by
    obtain ⟨he,hclock⟩ := mem_filter.mp he
    obtain ⟨i,_,_,_,co,de,_⟩ := mem_filter.mp (mem_filter.mp he).1
    exact ⟨i,hclock,co,de⟩
  let a := s.min' ne
  let b := s.max' ne
  obtain ⟨ha,ca,_,da⟩ := mem a (s.min'_mem ne)
  obtain ⟨hb,cb,_,_⟩ := mem b (s.max'_mem ne)
  have ap := (mem_Icc.mp ha).1
  have bh := (mem_Icc.mp hb).2
  have bp := (mem_Icc.mp hb).1
  have w := narrow x d a b hd ap (s.min'_le b (s.max'_mem ne)) bh (ca.trans cb.symm)
  have gap : a + 6*m ≤ b := by
    by_contra! u
    have k := packedSix s a m (fun e he =>
      ⟨s.min'_le _ he,lt_of_le_of_lt (s.le_max' _ he) u,(mem e he).2.2.1⟩)
    omega
  refine ⟨by omega,by omega,?_⟩
  unfold clock at ca cb
  have hi : 6*x < (n+1)*(d*a) := (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
  have lo : n*(d*b) ≤ 6*x := Nat.le_div_iff_mul_le (by positivity : 0 < d*b) |>.mp cb.ge
  have lt : n*b < (n+1)*a := by
    apply Nat.lt_of_mul_lt_mul_left (a:=d)
    nlinarith only [lo,hi]
  nlinarith only [lt,bh,gap,Nat.mul_le_mul_left n gap]

theorem fiveEmpty (x d : ℕ) (hd : 0 < d)
    (h : d ≤ 192 ∨ ht x ≤ d+96) : layer x d 5 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro n hn
  have z := sixStart x d n 5 16 hd (by decide) hn
  omega

theorem fiveSmall (x : ℕ) (h : ht x ≤ 289) : BaseCharge x 5 := by
  rw [baseCriterion]
  have e : stock x 5 (ht x) = 0 := by
    apply sum_eq_zero
    intro d hd
    have dp := (mem_Icc.mp hd).1
    simp [fiveEmpty x d dp (by omega)]
  simp [e]
#print axioms packedSix
#print axioms sixStart
#print axioms fiveEmpty
#print axioms fiveSmall

def mixed45 (x : ℕ) := ∑ d ∈ Icc 1 (ht x), (layer x d 4).card * (layer x d 5).card
def donors45 (x : ℕ) := ∑ d ∈ Icc 1 (ht x),
  if 2*(layer x d 5).card < (layer x d 4).card then 1 else 0

theorem oneSpare (a b : ℕ) :
    4*(a*b) + (if 2*b < a then 1 else 0) ≤ a^2+4*b^2 := by
  split
  · rename_i h
    have z : (2*b:ℤ)+1 ≤ a := by omega
    have t : (4:ℤ)*(a*b)+1 ≤ (a:ℤ)^2+4*(b:ℤ)^2 := by
      nlinarith [sq_nonneg ((a:ℤ)-2*b-1)]
    exact_mod_cast t
  · have t : (4:ℤ)*(a*b) ≤ (a:ℤ)^2+4*(b:ℤ)^2 := by
      nlinarith [sq_nonneg ((a:ℤ)-2*b)]
    rw [Nat.add_zero]
    exact_mod_cast t

theorem donorBound (x : ℕ) :
    4*mixed45 x + donors45 x ≤ stock x 4 (ht x) + 4*stock x 5 (ht x) := by
  unfold mixed45 donors45 stock
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun d _ => oneSpare _ _

theorem donorsPay (x : ℕ) (h : 8*stock x 5 (ht x) ≤ 4*mixed45 x + donors45 x) :
    BaseCharge x 5 := by
  rw [baseCriterion]
  norm_num
  have b := donorBound x
  omega

theorem mixedPay (x : ℕ) (h : 2*stock x 5 (ht x) ≤ mixed45 x) :
    BaseCharge x 5 := donorsPay x (by omega)

#print axioms donorBound
#print axioms donorsPay
#print axioms mixedPay

def linearSlots (a b : ℕ) := b*(a-b) + b*(a-3*b)

theorem slotsCap (a b : ℕ) : 4*linearSlots a b ≤ a^2 := by
  unfold linearSlots
  by_cases lo : a ≤ b
  · rw [Nat.sub_eq_zero_of_le lo,Nat.sub_eq_zero_of_le (show a ≤ 3*b by omega)]
    simp
  by_cases hi : a ≤ 3*b
  · rw [Nat.sub_eq_zero_of_le hi,mul_zero,add_zero]
    zify [show b ≤ a by omega]
    nlinarith [sq_nonneg ((a:ℤ)-2*b)]
  · have q : (4:ℤ)*((b:ℤ)*(a-b:ℤ)+b*(a-3*b:ℤ)) ≤ (a:ℤ)^2 := by
      nlinarith [sq_nonneg ((a:ℤ)-4*b)]
    zify [show b ≤ a by omega,show 3*b ≤ a by omega]
    exact q

def scaledHeavy (x j d : ℕ) := 2^(j-5)*(layer x d j).card
def slots (x j : ℕ) := ∑ d ∈ Icc 1 (ht x), linearSlots (layer x d 4).card (scaledHeavy x j d)

theorem slotsPay (x j : ℕ) (hj : 5 ≤ j)
    (h : (∑ d ∈ Icc 1 (ht x), (scaledHeavy x j d)^2) ≤ slots x j) :
    BaseCharge x j := by
  rw [baseCriterion]
  have e : 4^(j-4) = 4*(2^(j-5))^2 := by
    rw [show j-4 = 1+(j-5) by omega,pow_add, pow_one,← pow_mul,Nat.mul_comm (j-5) 2,pow_mul]
    rfl
  rw [e,mul_assoc]
  have u : (2^(j-5))^2 * stock x j (ht x) ≤ slots x j := by
    simpa only [scaledHeavy,mul_pow,← mul_sum,stock] using h
  apply (Nat.mul_le_mul_left 4 u).trans
  unfold slots stock
  rw [mul_sum]
  exact sum_le_sum fun d _ => slotsCap _ _

theorem allSlots (h : ∀ x : ℕ, 0 < x → ∀ j, 5 ≤ j → j < depth x →
    (∑ d ∈ Icc 1 (ht x), (scaledHeavy x j d)^2) ≤ slots x j) : U A := by
  apply baseSuffices
  intro x hx j hj hd
  by_cases eq : j = 4
  · subst j
    simp [baseCriterion]
  exact slotsPay x j (by omega) (h x hx j (by omega) hd)
#print axioms slotsCap
#print axioms slotsPay
#print axioms allSlots
end
end WindCap

namespace WindCap
theorem clippedFive (x : ℕ)
    (h : stock x 5 (ht x) ≤ ∑ d ∈ Icc 1 (ht x),
      (layer x d 5).card * ((layer x d 4).card - (layer x d 5).card)) :
    BaseCharge x 5 := by
  apply slotsPay x 5 (by decide)
  simp only [scaledHeavy,show 5-5=0 by decide,pow_zero,one_mul,slots,linearSlots]
  exact h.trans (sum_le_sum fun _ _ => Nat.le_add_right _ _)
#print axioms clippedFive
end WindCap
