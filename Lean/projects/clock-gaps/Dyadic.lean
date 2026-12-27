import Mathlib
open Finset
namespace ClockGrid
set_option maxHeartbeats 1200000

abbrev Pair := ℕ × ℕ
def common (p : Pair) := Nat.gcd p.1 p.2
def Short (Y L : ℕ) (p : Pair) : Prop :=
  0 < p.1 ∧ p.1 ≤ Y ∧ p.1 < p.2 ∧ p.2 - p.1 ≤ L

theorem packing (s : Finset Pair) (Y L g : ℕ)
    (hs : ∀ p ∈ s, Short Y L p ∧ common p = g) :
    s.card ≤ Y/g * (L/g) := by
  let f : Pair → Pair := fun p => (p.1/g, (p.2-p.1)/g)
  have recov (p : Pair) (hp : p ∈ s) :
      (f p).1*g = p.1 ∧ (f p).2*g = p.2-p.1 := by
    have h := (hs p hp).2
    have a : g ∣ p.1 := h ▸ Nat.gcd_dvd_left _ _
    have b : g ∣ p.2 := h ▸ Nat.gcd_dvd_right _ _
    exact ⟨Nat.div_mul_cancel a, Nat.div_mul_cancel (Nat.dvd_sub b a)⟩
  have hcard : s.card ≤ ((Icc 1 (Y/g)) ×ˢ (Icc 1 (L/g))).card := by
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨a,b,c,d⟩ := (hs p hp).1
      obtain ⟨u,v⟩ := recov p hp
      refine mem_product.mpr ⟨mem_Icc.mpr ⟨?_,Nat.div_le_div_right b⟩,
        mem_Icc.mpr ⟨?_,Nat.div_le_div_right d⟩⟩
      · by_contra! h
        rw [show (f p).1 = 0 by omega, zero_mul] at u
        omega
      · by_contra! h
        rw [show (f p).2 = 0 by omega, zero_mul] at v
        omega
    · intro p hp q hq eq
      obtain ⟨a,b⟩ := recov p hp
      obtain ⟨c,d⟩ := recov q hq
      rw [eq] at a b
      have e := (hs p hp).1.2.2.1
      have i := (hs q hq).1.2.2.1
      exact Prod.ext (by omega) (by omega)
  simpa using hcard

theorem tail (s : Finset Pair) (Y L G : ℕ) (hG : 0 < G) (hL : G ≤ L)
    (hs : ∀ p ∈ s, Short Y L p ∧ G < common p)
    (w : Pair → ℝ) (hw : ∀ p ∈ s, |w p| ≤ 1) :
    |∑ p ∈ s, w p| ≤ (Y:ℝ)*L*(1/G - 1/L) := by
  have maps : ∀ p ∈ s, common p - 1 ∈ Ico G L := by
    intro p hp
    obtain ⟨⟨_,_,a,b⟩,c⟩ := hs p hp
    have d : common p ∣ p.2-p.1 :=
      Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt a) d
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  let F : ℕ → ℝ := fun i => -(1/(i:ℝ))
  refine (abs_sum_le_sum_abs w s).trans ?_
  rw [← sum_fiberwise_of_maps_to (g := fun p => common p - 1) maps]
  calc
    _ ≤ ∑ i ∈ Ico G L, (Y:ℝ)*L*(F (i+1)-F i) := by
      refine sum_le_sum fun i hi => ?_
      have ip : (0:ℝ) < i := by exact_mod_cast hG.trans_le (mem_Ico.mp hi).1
      let t := s.filter fun p => common p - 1 = i
      have ht := packing t Y L (i+1) (by
        intro p hp
        obtain ⟨a,b⟩ := mem_filter.mp hp
        have c := (hs p a).2
        exact ⟨(hs p a).1,by omega⟩)
      calc
        _ ≤ ∑ _p ∈ t, (1:ℝ) := sum_le_sum fun p hp => hw p (mem_filter.mp hp).1
        _ = (t.card:ℝ) := by simp
        _ ≤ (↑(Y/(i+1)):ℝ) * ↑(L/(i+1)) := by exact_mod_cast ht
        _ ≤ ((Y:ℝ)/↑(i+1:ℕ)) * ((L:ℝ)/↑(i+1:ℕ)) :=
          mul_le_mul Nat.cast_div_le Nat.cast_div_le (by positivity) (by positivity)
        _ ≤ _ := by
          unfold F
          push_cast
          field_simp
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) Y) (Nat.cast_nonneg (α := ℝ) L)]
    _ = _ := by rw [← mul_sum, sum_Ico_sub F hL]; unfold F; ring

#print axioms tail

def cells (s : Finset ℕ) (b : ℕ → ℕ) (w : ℕ → ℝ) :=
  ∑ k ∈ s.image b, (∑ a ∈ s with b a = k, w a)^2

def upper (s : Finset ℕ) (b : ℕ → ℕ) :=
  (s ×ˢ s).filter fun p => p.1 < p.2 ∧ b p.1 = b p.2

theorem expand (s : Finset ℕ) (b : ℕ → ℕ) (w : ℕ → ℝ) :
    cells s b w = ∑ a ∈ s, w a ^ 2 +
      2 * ∑ p ∈ upper s b, w p.1*w p.2 := by
  let f := fun a c => if a < c ∧ b a = b c then w a*w c else 0
  have hu : (∑ p ∈ upper s b, w p.1*w p.2) = ∑ a ∈ s, ∑ c ∈ s, f a c := by
    unfold upper
    rw [sum_filter, sum_product]
  have hd : cells s b w = ∑ a ∈ s, ∑ c ∈ s, if b c = b a then w a*w c else 0 := by
    let v := fun a => w a * ∑ c ∈ s with b c = b a, w c
    have eq : cells s b w = ∑ a ∈ s, v a := by
      rw [← sum_fiberwise_of_maps_to (g := b) (t := s.image b)
        (fun a ha => mem_image_of_mem b ha) v]
      refine sum_congr rfl fun k _ => ?_
      rw [sq, sum_mul]
      refine sum_congr rfl fun a ha => ?_
      unfold v
      rw [(mem_filter.mp ha).2]
    rw [eq]
    refine sum_congr rfl fun a _ => ?_
    unfold v
    rw [mul_sum, sum_filter]
  rw [hd, hu, two_mul]
  conv_rhs => arg 2; arg 2; rw [sum_comm]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  have h : w a ^ 2 = ∑ c ∈ s, if a = c then w a ^ 2 else 0 := by simp [ha]
  rw [h, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  unfold f
  rcases lt_trichotomy a c with l|l|l
  · simp [l, l.ne, not_lt.mpr l.le, eq_comm (a := b a)]
  · subst c; simp [sq]
  · simp [l, l.ne', not_lt.mpr l.le]
    rw [mul_comm (w a)]

theorem reduction (s : Finset ℕ) (b : ℕ → ℕ) (w : ℕ → ℝ)
    (Y L G : ℕ) (hG : 0 < G) (hL : G ≤ L)
    (hs : ∀ a ∈ s, 0 < a ∧ a ≤ Y)
    (hb : ∀ a ∈ s, ∀ c ∈ s, b a = b c → c-a ≤ L)
    (hw : ∀ a ∈ s, |w a| ≤ 1) :
    |cells s b w - (∑ a ∈ s, w a ^ 2) -
      2 * ∑ p ∈ upper s b with common p ≤ G, w p.1*w p.2| ≤
      2*((Y:ℝ)*L*(1/G-1/L)) := by
  rw [expand, add_sub_cancel_left, ← mul_sub,
    ← sum_filter_add_sum_filter_not (upper s b) (fun p => common p ≤ G)
      (fun p => w p.1*w p.2), add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply tail _ Y L G hG hL
  · intro p hp
    obtain ⟨a,u⟩ := mem_filter.mp hp
    obtain ⟨c,i,j⟩ := mem_filter.mp a
    obtain ⟨d,e⟩ := mem_product.mp c
    exact ⟨⟨(hs _ d).1,(hs _ d).2,i,hb _ d _ e j⟩,lt_of_not_ge u⟩
  · intro p hp
    obtain ⟨d,e⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
    rw [abs_mul]
    simpa using mul_le_mul (hw _ d) (hw _ e) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)

#print axioms reduction

theorem clockWidth (A Y N a c : ℕ) (ha : 0 < a) (_hc : 0 < c)
    (hY : a ≤ Y) (hN : 0 < N) (high : N ≤ A/a) (eq : A/a = A/c) :
    c-a ≤ Y/N := by
  apply (Nat.le_div_iff_mul_le hN).mpr
  by_cases h : c ≤ a
  · simp [Nat.sub_eq_zero_of_le h]
  have x := Nat.div_mul_le_self A c
  rw [← eq] at x
  have y := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self (A/a))
  refine (Nat.mul_le_mul_left (c-a) high).trans ?_
  rw [Nat.sub_mul]
  have z : c*(A/a) ≤ a*(A/a) + Y := by nlinarith
  omega

theorem gridWidth (L a c : ℕ) (hL : 0 < L) (eq : a/L = c/L) : c-a ≤ L := by
  have h := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self (c/L))
  rw [← eq] at h
  have := Nat.div_mul_le_self a L
  rw [Nat.succ_mul] at h
  omega

#print axioms clockWidth
#print axioms gridWidth

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

theorem strip {a c : ℕ} (ha : Squarefree a) (hc : Squarefree c) :
    Nat.Coprime (a / a.gcd c) (c / a.gcd c) ∧
    μ a * μ c = μ (a / a.gcd c) * μ (c / a.gcd c) := by
  let g := a.gcd c
  have da : g ∣ a := Nat.gcd_dvd_left _ _
  have dc : g ∣ c := Nat.gcd_dvd_right _ _
  have u : Squarefree (a/g*g) := by rwa [Nat.div_mul_cancel da]
  have v : Squarefree (c/g*g) := by rwa [Nat.div_mul_cancel dc]
  have x := isMultiplicative_moebius.map_mul_of_coprime (Nat.coprime_of_squarefree_mul u)
  have y := isMultiplicative_moebius.map_mul_of_coprime (Nat.coprime_of_squarefree_mul v)
  rw [Nat.div_mul_cancel da] at x
  rw [Nat.div_mul_cancel dc] at y
  constructor
  · exact (Nat.coprime_div_gcd_of_squarefree ha).of_dvd_right (Nat.div_dvd_of_dvd dc)
  · rw [x,y]
    change μ (a/g)*μ g*(μ (c/g)*μ g) = μ (a/g)*μ (c/g)
    linear_combination μ (a/g)*μ (c/g) * moebius_sq_eq_one_of_squarefree (ha.squarefree_of_dvd da)

def signed (a : ℕ) : ℝ := μ a
def primitive (p : Pair) := signed (p.1/common p) * signed (p.2/common p)

theorem signedReduction (s : Finset ℕ) (b : ℕ → ℕ)
    (Y L G : ℕ) (hG : 0 < G) (hL : G ≤ L)
    (hs : ∀ a ∈ s, 0 < a ∧ a ≤ Y)
    (hb : ∀ a ∈ s, ∀ c ∈ s, b a = b c → c-a ≤ L)
    (sf : ∀ a ∈ s, Squarefree a) :
    |cells s b signed - s.card -
      2 * ∑ p ∈ upper s b with common p ≤ G, primitive p| ≤
      2*((Y:ℝ)*L*(1/G-1/L)) := by
  have diag : ∑ a ∈ s, signed a ^ 2 = (s.card:ℝ) := by
    calc
      _ = ∑ _a ∈ s, (1:ℝ) := by
        refine sum_congr rfl fun a ha => ?_
        unfold signed
        exact_mod_cast moebius_sq_eq_one_of_squarefree (sf a ha)
      _ = _ := by simp
  have h := reduction s b signed Y L G hG hL hs hb (by
    intro a _
    unfold signed
    exact_mod_cast (abs_moebius_le_one (n := a)))
  rw [diag] at h
  have eq : (∑ p ∈ upper s b with common p ≤ G, signed p.1*signed p.2) =
      ∑ p ∈ upper s b with common p ≤ G, primitive p := by
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨d,e⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
    unfold primitive signed common
    exact_mod_cast (strip (sf _ d) (sf _ e)).2
  rwa [eq] at h

#print axioms signedReduction
end ClockGrid
