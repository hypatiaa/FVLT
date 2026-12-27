import Mathlib
open Finset
namespace ClockStrip
def x (h : ℕ) := (h*h+2)/3
theorem two {h d e : ℕ} (hh : 20 ≤ h) (lo : 84*h ≤ 100*d)
    (he : d < e) (top : e ≤ h) :
    h < d*e ∧ 6*x h / (d*e) = 2 ∧ 2 < e := by
  have p : 0 < d*e := Nat.mul_pos (by omega) (by omega)
  have up := Nat.mul_le_mul (he.le.trans top) top
  have low := Nat.mul_le_mul lo (lo.trans (Nat.mul_le_mul_left 100 he.le))
  have hs : 400 ≤ h*h := Nat.mul_le_mul hh hh
  have hx : 2*h*h ≤ 6*x h ∧ 6*x h ≤ 2*h*h+4 := by
    unfold x
    simp only [mul_assoc]
    omega
  refine ⟨?_, Nat.div_eq_of_lt_le ?_ ?_, by omega⟩
  · nlinarith [Nat.mul_le_mul_left h hh]
  · nlinarith
  · nlinarith
#print axioms two
def packet (w : ℕ → ℤ) (h d : ℕ) :=
  ∑ e ∈ Ioc d h, if h < d*e ∧ 6*x h / (d*e) = 2 ∧ 2 < e then w e else 0

theorem flat (w : ℕ → ℤ) {h d : ℕ} (hh : 20 ≤ h) (lo : 84*h ≤ 100*d) :
    packet w h d = ∑ e ∈ Ioc d h, w e := by
  apply sum_congr rfl
  intro e he
  obtain ⟨a,b⟩ := mem_Ioc.mp he
  exact ite_eq_left (two hh lo a b)

def residual (w : ℕ → ℤ) (H K d : ℕ) :=
  packet w K d - packet w H d -
    (if 90*K ≤ 100*d ∧ d < H then ∑ e ∈ Ioc H K, w e else 0)

theorem retained (w : ℕ → ℤ) {H K : ℕ} (hh : 20 ≤ H) (hk : H ≤ K)
    (s : Finset ℕ) (hs : ∀ d ∈ s, 84*K ≤ 100*d ∧ 100*d < 90*K ∧ d ≤ H) :
    (∑ d ∈ s, 2 * (residual w H K d)^2) =
    (s.card : ℤ) * (2 * (∑ e ∈ Ioc H K, w e)^2) := by
  have eq : ∀ d ∈ s, residual w H K d = ∑ e ∈ Ioc H K, w e := by
    intro d hd
    obtain ⟨a,b,c⟩ := hs d hd
    unfold residual
    rw [ite_eq_right (by omega), sub_zero, flat w (hh.trans hk) a, flat w hh (by omega)]
    have split : Ioc d K = Ioc d H ∪ Ioc H K := by ext e; simp; omega
    rw [split, sum_union (by rw [disjoint_left]; intro e; simp; omega)]
    ring
  trans ∑ _d ∈ s, 2 * (∑ e ∈ Ioc H K, w e)^2
  · apply sum_congr rfl
    intro d hd
    rw [eq d hd]
  · simp
#print axioms retained
theorem three {H K d e : ℕ} (hk : 100 ≤ K) (ratio : 20*H ≤ 19*K)
    (lo : 78*K ≤ 100*d) (he : d < e) :
    6*x H / (d*e) < 3 ∧
    ((e ≤ K ∧ K < d*e ∧ 6*x K / (d*e) = 3 ∧ 3 < e) ↔ e ≤ 2*x K / d) := by
  have dp : 0 < d := by omega
  have p := Nat.mul_pos dp (show 0 < e by omega)
  have low := Nat.mul_le_mul lo (lo.trans (Nat.mul_le_mul_left 100 he.le))
  have hs := Nat.mul_le_mul hk hk
  have rat := Nat.mul_le_mul ratio ratio
  have hx (n : ℕ) : 6*x n ≤ 2*n*n+4 := by
    unfold x
    simp only [mul_assoc]
    omega
  constructor
  · rw [Nat.div_lt_iff_lt_mul p]
    nlinarith only [hx H, rat, low, hs]
  rw [Nat.le_div_iff_mul_le dp]
  constructor
  · rintro ⟨_,_,eq,_⟩
    have u := (Nat.le_div_iff_mul_le p).mp eq.ge
    nlinarith
  · intro h
    refine ⟨?_, ?_, Nat.div_eq_of_lt_le ?_ ?_, by omega⟩
    · by_contra! bad
      nlinarith only [h, Nat.mul_le_mul lo bad.le, hx K, hs]
    · nlinarith only [low,hs,Nat.mul_le_mul_left K hk]
    · nlinarith
    · nlinarith only [low,hs,hx K]
#print axioms three
def p3 (w : ℕ → ℤ) (h d : ℕ) :=
  ∑ e ∈ Ioc d h, if h < d*e ∧ 6*x h / (d*e) = 3 ∧ 3 < e then w e else 0

theorem remains (w : ℕ → ℤ) {H K d : ℕ} (hk : 100 ≤ K) (ratio : 20*H ≤ 19*K)
    (lo : 78*K ≤ 100*d) :
    p3 w K d - p3 w H d = ∑ e ∈ Ioc d (2*x K/d), w e := by
  have zero : p3 w H d = 0 := by
    apply sum_eq_zero
    intro e he
    have lt := (three hk ratio lo (mem_Ioc.mp he).1).1
    exact ite_eq_right (fun h => lt.ne h.2.1)
  rw [zero, sub_zero]
  unfold p3
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext e
  simp only [mem_filter, mem_Ioc]
  by_cases he : d < e
  · have a := (three hk ratio lo he).2
    tauto
  · tauto

theorem concentration (s : Finset ℕ) (f : ℕ → ℤ) (m : ℤ) (hm : 0 ≤ m)
    (count : m ≤ 1000 * (s.card : ℤ)) (large : ∀ d ∈ s, m ≤ 2 * |f d|) :
    m^3 ≤ 4000 * ∑ d ∈ s, (f d)^2 := by
  have lb : (∑ _d ∈ s, m^2) ≤ ∑ d ∈ s, 4 * (f d)^2 := by
    apply sum_le_sum
    intro d hd
    nlinarith [large d hd, sq_abs (f d)]
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at lb
  nlinarith [mul_le_mul_of_nonneg_right count (sq_nonneg m)]
#print axioms remains
#print axioms concentration
theorem span {a d n l u h : ℕ} (hd : 0 < d) (hl : 0 < l)
    (ord : l ≤ u) (top : u ≤ h)
    (cl : a / (d*l) = n) (cu : a / (d*u) = n) :
    n * (u-l) < h := by
  have low := (Nat.le_div_iff_mul_le (Nat.mul_pos hd (hl.trans_le ord))).mp cu.ge
  have high := (Nat.div_lt_iff_lt_mul (Nat.mul_pos hd hl)).mp (Nat.lt_succ_of_le cl.le)
  have s : n*u < (n+1)*l := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le d)
    nlinarith only [low,high]
  rw [Nat.mul_sub]
  nlinarith [Nat.mul_le_mul_left n ord, Nat.sub_add_cancel (Nat.mul_le_mul_left n ord)]

theorem highClock {a d n h : ℕ} (hd : 0 < d) (s : Finset ℕ)
    (hs : ∀ e ∈ s, 0 < e ∧ e ≤ h ∧ a / (d*e) = n)
    (w : ℕ → ℤ) (hw : ∀ e ∈ s, |w e| ≤ 1) :
    (n : ℤ) * (∑ e ∈ s, w e)^2 ≤ ((h : ℤ)+n)*s.card := by
  by_cases ne : s.Nonempty
  · obtain ⟨lp,_,cl⟩ := hs _ (s.min'_mem ne)
    obtain ⟨_,ut,cu⟩ := hs _ (s.max'_mem ne)
    have st := span hd lp (s.min'_le _ (s.max'_mem ne)) ut cl cu
    have c := card_le_card (show s ⊆ Icc (s.min' ne) (s.max' ne) from
      fun e he => mem_Icc.mpr ⟨s.min'_le _ he,s.le_max' _ he⟩)
    rw [Nat.card_Icc] at c
    have b : n*s.card ≤ h+n := by
      have t := Nat.mul_le_mul_left n (show s.card ≤ s.max' ne - s.min' ne + 1 by omega)
      rw [Nat.mul_add, Nat.mul_one] at t
      omega
    have z : (n : ℤ)*s.card ≤ h+(n : ℤ) := by exact_mod_cast b
    have v : |∑ e ∈ s, w e| ≤ (s.card : ℤ) := by
      apply le_trans (abs_sum_le_sum_abs _ _)
      simpa using (sum_le_sum hw)
    calc
      _ ≤ (n : ℤ) * (s.card : ℤ)^2 := by
        apply mul_le_mul_of_nonneg_left _ (by omega)
        nlinarith [sq_abs (∑ e ∈ s, w e),abs_nonneg (∑ e ∈ s, w e)]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right z (show 0 ≤ (s.card : ℤ) by omega)]
  · simp [not_nonempty_iff_eq_empty.mp ne]
#print axioms highClock
end ClockStrip

