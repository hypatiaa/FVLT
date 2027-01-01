import PulseRate
import GramStrip
open GramLift Finset
namespace Pulse
noncomputable section

theorem fit (m : ℕ) : ∃ n : ℕ, n ≤ top n ∧ top n ≤ m ∧ m ≤ top n + 2 ∧ 3*n ≤ 2*m := by
  let n := Nat.sqrt (m^2/3)
  have lo : 3*n^2 ≤ m^2 := by
    have t := Nat.sqrt_le (m^2/3)
    unfold n
    rw [sq]
    omega
  have hi : m^2 < 3*(n+1)^2 := by
    have t := Nat.lt_succ_sqrt (m^2/3)
    unfold n
    simp only [Nat.succ_eq_add_one] at t
    rw [sq (Nat.sqrt _ + 1)]
    omega
  have a : top n * top n ≤ 3*n^2 := Nat.sqrt_le _
  have b : 3*n^2 < (top n + 1)*(top n + 1) := Nat.lt_succ_sqrt _
  have d : n ≤ top n := Nat.le_sqrt.mpr (by nlinarith)
  have c : top n ≤ m := by nlinarith
  refine ⟨n,d,c,?_,by nlinarith⟩
  have k : 3*n ≤ 2*top n+1 := by nlinarith
  by_contra! h
  nlinarith

theorem dif {a b : ℕ} (h : a ≤ b) :
    F b - F a = ∑ j ∈ Ioc a b, f j := by
  have e : F b = F a + ∑ j ∈ Ioc a b, f j := by
    unfold F
    rw [← sum_union (show Disjoint (Ioc 0 a) (Ioc a b) by
      simp only [disjoint_left,mem_Ioc]; intros; omega)]
    congr 1
    ext i
    simp only [mem_union,mem_Ioc]
    omega
  linarith

theorem fromBand {C p : ℝ} (hc : 0 ≤ C) (hp : 0 < p)
    (h : ∀ n, |∑ i ∈ band n 1, f i| ≤ C*(n:ℝ)^p) (m : ℕ) :
    |F m| ≤ (C+2)/(1-(2/3:ℝ)^p)*(m:ℝ)^p := by
  have hd : 0 < 1-(2/3:ℝ)^p :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hp)
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m=0
    · simp [hm,F,Real.zero_rpow hp.ne']
    obtain ⟨n,d,c,b,k⟩ := fit m
    have hl : (n:ℝ) ≤ (2/3:ℝ)*m := by
      have hh : 3*(n:ℝ) ≤ 2*m := by exact_mod_cast k
      linarith
    have ht := (ih n (by omega)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hl hp.le)
        (div_nonneg (by positivity) hd.le))
    rw [Real.mul_rpow (by norm_num) (by positivity)] at ht
    have gap : |F m - F (top n)| ≤ 2 := by
      rw [dif c]
      apply (abs_sum_le_sum_abs _ _).trans
      apply (sum_le_sum (s:=Ioc (top n) m) (fun i _ => GramLift.unit i)).trans
      simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc]
      exact_mod_cast (show m-top n ≤ 2 by omega)
    have main : |F (top n) - F n| ≤ C*(m:ℝ)^p := by
      rw [dif d]
      have a := h n
      simp only [band,Nat.div_one] at a
      exact a.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast d.trans c) hp.le) hc)
    have ge : 1 ≤ (m:ℝ)^p := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ m by omega)) hp.le
    have hh : |F m - F n| ≤ (C+2)*(m:ℝ)^p := by
      linarith [abs_sub_le (F m) (F (top n)) (F n)]
    calc
      |F m| ≤ |F m - F n| + |F n| := by simpa using abs_add_le (F m - F n) (F n)
      _ ≤ _ := (add_le_add hh ht).trans (le_of_eq (by field_simp; ring))

theorem pulseStrip {C p : ℝ} (hc : 0 ≤ C) (hp : 0 < p) (hp1 : p < 1)
    (h : ∀ n, ∃ t : ℝ, 0 < t ∧ mass n (pulse n t) + t ≤ C*(n:ℝ)^p + 1) :
    ∀ s : ℂ, p < s.re → riemannZeta s ≠ 0 := by
  have b : ∀ n, |∑ i ∈ band n 1, f i| ≤ (C+1)*(n:ℝ)^p := by
    intro n
    obtain ⟨t,ht,z⟩ := h n
    by_cases e : n = 0
    · simp [e,band,GramLift.top,Real.zero_rpow hp.ne']
    have ge : 1 ≤ (n:ℝ)^p := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) hp.le
    linarith [bandTotal n ht]
  have hd : 0 < 1-(2/3:ℝ)^p :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hp)
  exact GramStrip.prefixStrip (by positivity) hp.le hp1 (fromBand (by positivity) hp b)
end
#print axioms fit
#print axioms dif
#print axioms fromBand
#print axioms pulseStrip
end Pulse
