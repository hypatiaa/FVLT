import Mathlib
open Finset
namespace Locked
set_option maxHeartbeats 1500000

theorem rigid {A a b c n : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (bn : b ≤ n) (x : A / (a*b) = n) (z : A / (a*c) = n) : b = c := by
  have f : n*c < (n+1)*b := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le a)
    nlinarith only [(Nat.le_div_iff_mul_le (Nat.mul_pos ha hc)).mp z.ge,
      (Nat.div_lt_iff_lt_mul (Nat.mul_pos ha hb)).mp (Nat.lt_succ_of_le x.le)]
  have g : n*b < (n+1)*c := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le a)
    nlinarith only [(Nat.le_div_iff_mul_le (Nat.mul_pos ha hb)).mp x.ge,
      (Nat.div_lt_iff_lt_mul (Nat.mul_pos ha hc)).mp (Nat.lt_succ_of_le z.le)]
  rcases lt_trichotomy b c with h|h|h
  · nlinarith [Nat.mul_le_mul_left n h]
  · exact h
  · nlinarith [Nat.mul_le_mul_left n h]

def X (K : ℕ) := (K*K+2)/3
def tick (K d e : ℕ) := 6*X K/(d*e)

theorem band {y d e : ℕ} (hy : 1024 ≤ y) (hd : y ≤ d) (dd : d ≤ 2*y)
    (he : y^4 ≤ e) (ee : e ≤ 16*y^4) :
    let K := 16*y^4
    K < d*e ∧ 16*y^3 ≤ tick K d e ∧ tick K d e < 513*y^3 ∧ tick K d e < e := by
  dsimp [tick]
  have pos : 0 < y := by omega
  have p : 0 < d*e := Nat.mul_pos (by omega) (lt_of_lt_of_le (by positivity) he)
  have xx (k : ℕ) : 2*(k*k) ≤ 6*X k ∧ 6*X k ≤ 2*(k*k)+4 := by unfold X; omega
  obtain ⟨lo,hi⟩ := xx (16*y^4)
  have base := Nat.mul_le_mul hd he
  have upper : 6*X (16*y^4)/(d*e) < 513*y^3 := by
    rw [Nat.div_lt_iff_lt_mul p]
    nlinarith only [hi, Nat.mul_le_mul_left (513*y^3) base, Nat.mul_le_mul_right (y^7) hy, show 0 < y^7 by positivity]
  refine ⟨?_, ?_, upper, ?_⟩
  · nlinarith only [base, Nat.mul_le_mul_right (y^4) hy, show 0 < y^4 by positivity]
  · rw [Nat.le_div_iff_mul_le p]
    nlinarith only [lo,Nat.mul_le_mul_left (16*y^3) (Nat.mul_le_mul dd ee)]
  · exact upper.trans_le (by nlinarith only [he, Nat.mul_le_mul_right (y^3) hy, show 0 < y^3 by positivity])

theorem rowCost (s : Finset ℕ) (u : ℕ → ℝ) (L M : ℝ) (pl : 0 < L)
    (card : (s.card : ℝ) ≤ 513*L) (low : ∀ n ∈ s, 16*L ≤ (n:ℝ))
    (pm : 0 ≤ M) (mass : M ≤ ∑ n ∈ s, u n) :
    16*M^2 ≤ 513 * ∑ n ∈ s, (n:ℝ)*(u n)^2 := by
  have cs : 0 ≤ ∑ n ∈ s, ((513*L)^2*(u n)^2 - (2*513*L*M)*u n + M^2) := by
    apply sum_nonneg
    intro i _
    nlinarith only [sq_nonneg (513*L*u i-M)]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul] at cs
  have t : 16*L*(∑ n ∈ s, (u n)^2) ≤ ∑ n ∈ s, (n:ℝ)*(u n)^2 := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (low i hi) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < 513*L by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ 513^2*L by positivity),
    mul_le_mul_of_nonneg_right card (sq_nonneg M), cs,
    mul_le_mul_of_nonneg_left mass (show 0 ≤ 2*513*L*M by positivity)]
#print axioms rigid
#print axioms band
#print axioms rowCost
def Swap (e f : ℕ) : Prop := ∃ a p q r : ℕ, 0 < a ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧
    ((e = a*(p*q) ∧ f = a*r) ∨ (e = a*r ∧ f = a*(p*q)))

theorem isolated {K d e f y : ℕ} (hy : 1024 ≤ y) (hd : 0 < d)
    (big : 16*y^3 ≤ tick K d e)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ e → p ≤ 2*y)
    (same : tick K d e = tick K d f) (edge : Swap e f) : e = f := by
  obtain ⟨a,p,q,r,ha,hp,hq,hr,h⟩ := edge
  have y2 : 2*y*(2*y) ≤ tick K d e := by
    nlinarith only [big,Nat.mul_le_mul_right (y^2) hy, sq_nonneg y]
  have y1 : 2*y ≤ tick K d e := by nlinarith
  have eq : ∀ b c : ℕ, 0 < b → 0 < c → e = a*b → f = a*c → b ≤ tick K d e → e = f := by
    intro b c hb hc eb fc bn
    have u : b = c := by
      apply rigid (A := 6*X K) (Nat.mul_pos hd ha) hb hc bn
      · rw [mul_assoc, ← eb]; rfl
      · rw [mul_assoc, ← fc]; exact same.symm
    rw [eb,fc,u]
  rcases h with ⟨eb,fc⟩|⟨eb,fc⟩
  · apply eq _ _ (Nat.mul_pos hp.pos hq.pos) hr.pos eb fc
    have pp := smooth p hp (by rw [eb]; exact dvd_mul_of_dvd_right (dvd_mul_right p q) a)
    have qq := smooth q hq (by rw [eb]; exact dvd_mul_of_dvd_right (dvd_mul_left q p) a)
    exact (Nat.mul_le_mul pp qq).trans y2
  · apply eq _ _ hr.pos (Nat.mul_pos hp.pos hq.pos) eb fc
    exact (smooth r hr (by rw [eb]; exact dvd_mul_left r a)).trans y1

theorem unavoidable (y d : ℕ) (hy : 1024 ≤ y) (hd : y ≤ d) (dd : d ≤ 2*y)
    (E : Finset ℕ) (region : ∀ e ∈ E, y^4 ≤ e ∧ e ≤ 16*y^4)
    (smooth : ∀ e ∈ E, ∀ p : ℕ, p.Prime → p ∣ e → p ≤ 2*y)
    (U : ℕ → Finset ℕ)
    (cover : ∀ e ∈ E, e ∈ U (tick (16*y^4) d e) ∨
      ∃ f, f ≠ e ∧ tick (16*y^4) d e = tick (16*y^4) d f ∧ Swap e f) :
    16*(E.card : ℝ)^2 ≤ 513 * ∑ n ∈ (Ico (16*y^3) (513*y^3) : Finset ℕ), (n:ℝ)*((U n).card:ℝ)^2 := by
  let s := Ico (16*y^3) (513*y^3)
  let t := tick (16*y^4) d
  have inner (e) (he : e ∈ E) : t e ∈ s ∧ e ∈ U (t e) := by
    obtain ⟨l,u⟩ := region e he
    obtain ⟨_,b,c,_⟩ := band hy hd dd l u
    refine ⟨mem_Ico.mpr ⟨b,c⟩, ?_⟩
    rcases cover e he with h|⟨f,hf,hs,sw⟩
    · exact h
    · exact (hf (isolated hy (by omega) b (smooth e he) hs sw).symm).elim
  apply rowCost s (fun n => ((U n).card : ℝ)) (y^3 : ℕ) E.card
  · have : 0 < y := by omega
    positivity
  · unfold s
    rw [Nat.card_Ico]
    exact_mod_cast Nat.sub_le (513*y^3) (16*y^3)
  · intro n hn
    exact_mod_cast (mem_Ico.mp hn).1
  · positivity
  · have sub : E ⊆ s.biUnion U := fun e he =>
      mem_biUnion.mpr ⟨t e,(inner e he).1,(inner e he).2⟩
    exact_mod_cast (card_le_card sub).trans (card_biUnion_le)
#print axioms unavoidable
def pool (P : Finset ℕ) := (P.powersetCard 4).image (fun S => ∏ p ∈ S, p)

theorem primeBand (y : ℕ) (hy : 1024 ≤ y) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ y ≤ p ∧ p ≤ 2*y)
    (U : ℕ → ℕ → Finset ℕ)
    (cover : ∀ d ∈ P, ∀ e ∈ pool P, e ∈ U d (tick (16*y^4) d e) ∨
      ∃ f, f ≠ e ∧ tick (16*y^4) d e = tick (16*y^4) d f ∧ Swap e f) :
    (P.card:ℝ) * (16*(P.card.choose 4 : ℝ)^2) ≤
      513 * ∑ d ∈ P, ∑ n ∈ (Ico (16*y^3) (513*y^3) : Finset ℕ), (n:ℝ)*((U d n).card:ℝ)^2 := by
  have fac : ∀ S ∈ P.powersetCard 4, Nat.primeFactors (∏ p ∈ S, p) = S := by
    intro S hS
    exact Nat.primeFactors_prod fun p h => (hp p ((mem_powersetCard.mp hS).1 h)).1
  have count : (pool P).card = P.card.choose 4 := by
    unfold pool
    rw [card_image_of_injOn, card_powersetCard]
    intro a ha b hb hab
    exact (fac a ha).symm.trans ((congrArg Nat.primeFactors hab).trans (fac b hb))
  have rangeE : ∀ e ∈ pool P, y^4 ≤ e ∧ e ≤ 16*y^4 := by
    intro e he
    obtain ⟨S,hS,rfl⟩ := mem_image.mp he
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hS
    have l : (∏ _p ∈ S, y) ≤ ∏ p ∈ S, p := prod_le_prod (fun p h => (hp p (sub h)).2.1)
    have u : (∏ p ∈ S, p) ≤ ∏ _p ∈ S, 2*y := prod_le_prod (fun p h => (hp p (sub h)).2.2)
    simp only [prod_const,card,mul_pow] at l u
    exact ⟨l,by norm_num at u; exact u⟩
  have sm : ∀ e ∈ pool P, ∀ p : ℕ, p.Prime → p ∣ e → p ≤ 2*y := by
    intro e he p prime dv
    have pos : 0 < e := lt_of_lt_of_le (pow_pos (by omega : 0 < y) 4) (rangeE e he).1
    have m := (Nat.mem_primeFactors.mpr ⟨prime,dv,pos.ne'⟩)
    obtain ⟨S,hS,rfl⟩ := mem_image.mp he
    rw [fac S hS] at m
    exact (hp p ((mem_powersetCard.mp hS).1 m)).2.2
  rw [← count, ← nsmul_eq_mul, ← sum_const, mul_sum]
  apply sum_le_sum
  intro d hd
  exact unavoidable y d hy (hp d hd).2.1 (hp d hd).2.2 (pool P) rangeE sm (U d) (cover d hd)
#print axioms primeBand
end Locked
