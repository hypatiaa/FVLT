import Mathlib
open Finset
namespace Positive
noncomputable section
def flip (p : Bool) : ℝ := if p then 1 else -1

theorem edge (s : Finset ℕ) (g : ℕ) (a x y : ℕ → ℝ) (p q : Bool)
    (recw : ∑ d ∈ s, a d = a g)
    (proper : ∀ d ∈ s, x d = -1 ∧ y d = -1) :
    (∑ d ∈ s, a d * x d * y d) + a g * flip p * flip q =
    if p = q then 2*a g else 0 := by
  have h : (∑ d ∈ s, a d * x d * y d) = a g := by
    refine Eq.trans (sum_congr rfl ?_) recw
    intro d hd
    rw [(proper d hd).1, (proper d hd).2]
    ring
  rw [h]
  cases p <;> cases q <;> simp [flip] <;> ring

theorem properComposite (k u : ℕ) (hk : 1 < k) (hu : 1 < u) :
    ¬ Nat.Prime (k*u) := by
  intro h
  rcases (Nat.dvd_prime h).mp (dvd_mul_right k u) with h1 | h2
  · omega
  · exact (ne_of_lt (show k < k*u from by nlinarith)) h2

theorem gram (s D : Finset ℕ) (a P C : ℕ → ℝ) (z : ℕ → ℕ → ℝ)
    (ha : ∀ d ∈ D, 0 ≤ a d) :
    (∑ i ∈ s, P i)^2 ≤
    ∑ i ∈ s, ∑ j ∈ s, (P i*P j + C i*C j + ∑ d ∈ D, a d*z d i*z d j) := by
  have hs (v : ℕ → ℝ) :
      (∑ i ∈ s, ∑ j ∈ s, v i*v j) = (∑ i ∈ s, v i)^2 := by
    rw [sq, sum_mul]
    simp only [mul_sum]
  have hn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, ∑ d ∈ D, a d*z d i*z d j := by
    simp_rw [show ∀ i, (∑ j ∈ s, ∑ d ∈ D, a d*z d i*z d j) =
      ∑ d ∈ D, ∑ j ∈ s, a d*z d i*z d j from fun i => sum_comm]
    rw [sum_comm]
    apply sum_nonneg
    intro d hd
    simp only [mul_assoc, ← mul_sum, ← sum_mul]
    exact mul_nonneg (ha d hd) (mul_self_nonneg _)
  simp only [sum_add_distrib, hs]
  linarith [sq_nonneg (∑ i ∈ s, C i)]

theorem mass (N : ℕ) (hN : 1 ≤ N) (b r : ℕ → ℝ)
    (hb : ∀ n, 0 ≤ b n) (hr : ∀ k, 0 ≤ r k)
    (recb : ∀ n ∈ Icc 1 N, b n = (if n = 1 then 1 else 0) +
      ∑ k ∈ Icc 5 N, if k ∣ n then r k * b (n/k) else 0)
    (rho : ∑ k ∈ Icc 5 N, r k ≤ 99/100) :
    ∑ n ∈ Icc 1 N, b n ≤ 100 := by
  let S := Icc 1 N
  have bound (k : ℕ) (hk : k ∈ Icc 5 N) :
      (∑ n ∈ S, if k ∣ n then r k * b (n/k) else 0) ≤ r k * ∑ n ∈ S, b n := by
    have kp : 0 < k := by have := (mem_Icc.mp hk).1; omega
    rw [← sum_filter, ← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hr k)
    let T := S.filter (fun n => k ∣ n)
    have inj : Set.InjOn (fun n => n/k) (↑T : Set ℕ) := by
      intro n hn m hm he
      change n/k = m/k at he
      calc
        n = k*(n/k) := (Nat.mul_div_cancel' (mem_filter.mp hn).2).symm
        _ = m := by rw [he, Nat.mul_div_cancel' (mem_filter.mp hm).2]
    rw [← sum_image inj]
    apply sum_le_sum_of_subset_of_nonneg
    · intro m hm
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
      obtain ⟨hn,hkn⟩ := mem_filter.mp hn
      obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hkn) kp, (Nat.div_le_self _ _).trans hn2⟩
    · exact fun i _ _ => hb i
  have sub : (∑ n ∈ S, b n) ≤ 1 + (∑ k ∈ Icc 5 N, r k) * ∑ n ∈ S, b n := by
    conv_lhs => rw [sum_congr (s₂ := S) rfl recb, sum_add_distrib, sum_comm (s := S) (t := Icc 5 N)]
    rw [sum_mul]
    have one : 1 ∈ S := mem_Icc.mpr ⟨le_rfl,hN⟩
    simp only [sum_ite_eq', ite_eq_left one]
    exact add_le_add le_rfl (sum_le_sum bound)
  have h := mul_le_mul_of_nonneg_right rho (show 0 ≤ ∑ n ∈ S, b n from sum_nonneg fun i _ => hb i)
  change (∑ n ∈ S, b n) ≤ 100
  linarith
#print axioms mass

theorem signedTest (h pc cap : ℤ) :
    h + pc ≤ cap ↔ h - cap ≤ -pc := by omega

theorem forcedMixed (s : Finset ℕ) (w H PC B : ℕ → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (ok : ∀ i ∈ s, H i + PC i ≤ B i) :
    (∑ i ∈ s, w i * max (H i - B i) 0) ≤
    ∑ i ∈ s, w i * max (-PC i) 0 := by
  apply sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (max_le_max (by linarith [ok i hi]) le_rfl) (hw i hi)

theorem obstruction (s : Finset ℕ) (w H B : ℕ → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (primeSq diag tail exempt : ℝ)
    (lower : primeSq ≤ diag + 2*(tail + exempt + ∑ i ∈ s, w i * H i)) :
    primeSq - diag - 2*(tail + exempt + ∑ i ∈ s, w i * B i) ≤
    2 * ∑ i ∈ s, w i * max (H i - B i) 0 := by
  have h : (∑ i ∈ s, w i * H i) - (∑ i ∈ s, w i * B i) ≤
      ∑ i ∈ s, w i * max (H i - B i) 0 := by
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hw i hi)
  linarith

#print axioms signedTest
#print axioms forcedMixed
#print axioms obstruction

#print axioms edge
#print axioms properComposite
#print axioms gram
end
end Positive
