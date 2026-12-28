import Mathlib
open Finset
namespace PhasorBridge
noncomputable section

def shell (q n : ℕ) (mu : ℕ → ℂ) : ℂ :=
  ∑ d ∈ q.divisors, if d ∣ n then (d : ℂ) * mu (q / d) else 0

theorem dilate (N d : ℕ) (hd : 0 < d) (w : ℕ → ℂ) :
    (∑ n ∈ Icc 1 N, if d ∣ n then w n else 0) =
    ∑ k ∈ Icc 1 (N / d), w (d*k) := by
  rw [← sum_filter]
  symm
  apply sum_bij' (fun k _ => d*k) (fun n _ => n/d)
  · intro k hk
    obtain ⟨h1,h2⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd h1, by
      rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp h2⟩, dvd_mul_right d k⟩
  · intro n hn
    obtain ⟨h,hdiv⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr (by
      simpa using Nat.le_of_dvd h1 hdiv), Nat.div_le_div_right h2⟩
  · intro k _
    exact Nat.mul_div_cancel_left k hd
  · intro n hn
    exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intros; rfl

theorem shell_prefix (N q : ℕ) (mu w : ℕ → ℂ) :
    (∑ n ∈ Icc 1 N, shell q n mu * w n) =
    ∑ d ∈ q.divisors, (d : ℂ) * mu (q / d) * ∑ k ∈ Icc 1 (N / d), w (d*k) := by
  simp only [shell, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← dilate N d (Nat.pos_of_mem_divisors hd), mul_sum]
  simp [ite_mul, mul_ite]

theorem eta_sign (n : ℕ) :
    (if Even n then (-1 : ℂ) else 1) = -((-1 : ℂ)^n) := by
  rcases Nat.even_or_odd n with h|h
  · simp [h, h.neg_one_pow]
  · simp [Nat.not_even_iff_odd.mpr h, h.neg_one_pow]

theorem shell_pair (z : ℂ) (hz : z^6 = -1) (n : ℕ) :
    z^(5*n) + z^(7*n) = (-1 : ℂ)^n * (z^n + z^(11*n)) := by
  have h12 : z^12 = 1 := by rw [show 12=6*2 by decide,pow_mul,hz]; norm_num
  rw [← hz, ← pow_mul, mul_add, ← pow_add, ← pow_add,
    show 6*n+n = 7*n by omega, show 6*n+11*n = 12*n+5*n by omega,
    pow_add, pow_mul z 12, h12, one_pow, one_mul, add_comm]

theorem eta_exchange (z : ℂ) (hz : z^6 = -1) (N : ℕ) (w : ℕ → ℂ) :
    (∑ n ∈ Icc 1 N, (if Even n then (-1 : ℂ) else 1) * (z^n + z^(11*n)) * w n) =
    -∑ n ∈ Icc 1 N, (z^(5*n) + z^(7*n)) * w n := by
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun n _ => by rw [eta_sign, shell_pair z hz, neg_mul, neg_mul]

theorem mobius_prefix (N q : ℕ) (w : ℕ → ℂ) :
    (∑ n ∈ Icc 1 N, shell q n (fun k => (ArithmeticFunction.moebius k : ℂ)) * w n) =
    ∑ d ∈ q.divisors, (d : ℂ) * (ArithmeticFunction.moebius (q / d) : ℂ) *
      ∑ k ∈ Icc 1 (N / d), w (d*k) :=
  shell_prefix _ _ _ _

theorem eta_shell (n : ℕ) :
    (if Even n then (-1 : ℂ) else 1) =
    -shell 2 n (fun k => (ArithmeticFunction.moebius k : ℂ)) := by
  have h : Nat.divisors 2 = {1,2} := by decide
  have hm := ArithmeticFunction.moebius_apply_prime Nat.prime_two
  simp [shell, h, hm, even_iff_two_dvd]
  split <;> norm_num

theorem tail_landing (w : ℕ → ℂ) (hw : w 1 = 1) (N : ℕ) (h : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, w n) = 0 ↔ (∑ n ∈ Icc 2 N, w n) = -1 := by
  have he : Icc 1 N = insert 1 (Icc 2 N) := by ext; simp; omega
  rw [he, sum_insert (by simp), hw, add_comm, ← eq_neg_iff_add_eq_zero]

theorem dirichlet_prefix (N q : ℕ) (s : ℂ) :
    (∑ n ∈ Icc 1 N, shell q n (fun k => (ArithmeticFunction.moebius k : ℂ)) *
      (n : ℂ) ^ (-s)) =
    ∑ d ∈ q.divisors, (d : ℂ) * (ArithmeticFunction.moebius (q / d) : ℂ) *
      ((d : ℂ) ^ (-s) * ∑ k ∈ Icc 1 (N / d), (k : ℂ) ^ (-s)) := by
  rw [mobius_prefix N q (fun n => (n : ℂ) ^ (-s))]
  refine sum_congr rfl fun d _ => ?_
  apply congrArg (fun a : ℂ => (d : ℂ) * (ArithmeticFunction.moebius (q / d) : ℂ) * a)
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]

theorem paired_even_prefix (z : ℂ) (hz : z^6 = -1) (N : ℕ) (w : ℕ → ℂ) :
    (∑ n ∈ Icc 1 N, ((z^n + z^(11*n)) + (z^(5*n) + z^(7*n))) * w n) =
    ∑ k ∈ Icc 1 (N / 2), 2 * (z^(2*k) + z^(11*(2*k))) * w (2*k) := by
  rw [← dilate N 2 (by decide) (fun n => 2 * (z^n + z^(11*n)) * w n)]
  refine sum_congr rfl fun n _ => ?_
  rw [shell_pair z hz]
  rcases Nat.even_or_odd n with h|h
  · rw [ite_eq_left (even_iff_two_dvd.mp h), h.neg_one_pow]; ring
  · rw [ite_eq_right (mt even_iff_two_dvd.mpr (Nat.not_even_iff_odd.mpr h)), h.neg_one_pow]; ring

theorem joint_saving (a b : ℂ) :
    Complex.normSq (a+b) < Complex.normSq a + Complex.normSq b ↔
      (a * starRingEnd ℂ b).re < 0 := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  constructor <;> intro h <;> nlinarith

theorem squeeze (X : ℕ) (hx : 1 ≤ X) (B : ℕ) (j S : ℕ → ℝ)
    (hj : ∀ r, 0 ≤ j r) (h1 : j 1 = 1) :
    S X ^ 2 ≤ ∑ r ∈ (Icc 1 X).filter (fun r => Nat.Coprime r B), j r * S (X / r)^2 := by
  have h := single_le_sum (f := fun r => j r * S (X/r)^2)
    (fun r _ => mul_nonneg (hj r) (sq_nonneg _))
    (show 1 ∈ (Icc 1 X).filter (fun r => Nat.Coprime r B) by simp [hx])
  simpa [h1] using h
end
end PhasorBridge
#print axioms PhasorBridge.shell_prefix
#print axioms PhasorBridge.eta_exchange
#print axioms PhasorBridge.squeeze
#print axioms PhasorBridge.mobius_prefix
#print axioms PhasorBridge.eta_shell
#print axioms PhasorBridge.tail_landing
#print axioms PhasorBridge.dirichlet_prefix
#print axioms PhasorBridge.paired_even_prefix
#print axioms PhasorBridge.joint_saving
#print axioms PhasorBridge.dilate
#print axioms PhasorBridge.eta_sign
#print axioms PhasorBridge.shell_pair
