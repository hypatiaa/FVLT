import Mathlib.Analysis.Complex.Basic
import OffsetMean
open Finset RawCut ComplexConjugate
namespace ShortOffset

theorem span (N Y n m a T : ℕ) (hn : N ≤ n) (hm : m ≤ N+Y)
    (hy : Y ≤ N) (ha : N < a) (ht : T ≤ 4) :
    edge (T*m*m) a ≤ edge (T*n*n) a + 6*Y := by
  have h : T*m*m ≤ T*n*n + 6*Y*(2*a) := by
    have k : m*m ≤ n*n+3*Y*N := by
      nlinarith [Nat.mul_le_mul hm hm,Nat.mul_le_mul hn hn,Nat.mul_le_mul_left Y hy]
    nlinarith [Nat.mul_le_mul_left T k,Nat.mul_le_mul ht (Nat.mul_le_mul_left Y ha.le)]
  unfold edge
  have p : 0 < 2*a := by omega
  have q : T*n*n < (T*n*n/(2*a)+1)*(2*a) :=
    (Nat.div_lt_iff_lt_mul p).mp (by omega)
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul p).mpr
  nlinarith

theorem energy (A B : Finset ℕ) (z : ℕ → ℕ → ℂ) :
    ∑ a ∈ A, ‖∑ t ∈ B, z a t‖^2 =
      ∑ t ∈ B, ∑ u ∈ B, (∑ a ∈ A, z a t * conj (z a u)).re := by
  have h (x : ℂ) : ‖x‖^2 = (x * conj x).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp only [h,map_sum,sum_mul,mul_sum,Complex.re_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]

theorem gram (A B : Finset ℕ) (w : ℕ → ℂ) (z : ℕ → ℕ → ℂ)
    (hw : ∀ a ∈ A, ‖w a‖ ≤ 1) :
    ‖∑ a ∈ A, w a * ∑ t ∈ B, z a t‖^2 ≤
      A.card * ∑ t ∈ B, ∑ u ∈ B, ‖∑ a ∈ A, z a t * conj (z a u)‖ := by
  have h : ‖∑ a ∈ A, w a * ∑ t ∈ B, z a t‖ ≤ ∑ a ∈ A, ‖∑ t ∈ B, z a t‖ := by
    apply le_trans (norm_sum_le _ _)
    apply sum_le_sum
    intro a ha
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hw a ha) (norm_nonneg _)).trans (by rw [one_mul])
  have c := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (fun a => ‖∑ t ∈ B, z a t‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at c
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) h 2)
  apply c.trans
  rw [energy]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => Complex.re_le_norm _

theorem total (I : Finset ℕ) (H : ℕ) (C : ℤ) (E : ℕ → ℤ)
    (h : ∀ i ∈ I, |E i| ≤ H*C) :
    ∑ i ∈ I, |E i| ≤ I.card*(H*C) := by
  simpa using sum_le_sum h

theorem persistence (I : Finset ℕ) (E : ℕ → ℤ) (d B : ℤ)
    (h : ∀ i ∈ I, d ≤ E i) (hb : |∑ i ∈ I, E i| ≤ B) :
    I.card*d ≤ B := by
  have p := sum_le_sum h
  simp only [sum_const,nsmul_eq_mul] at p
  exact p.trans ((le_abs_self _).trans hb)

end ShortOffset

#print axioms ShortOffset.span
#print axioms ShortOffset.energy
#print axioms ShortOffset.gram
#print axioms ShortOffset.total
#print axioms ShortOffset.persistence
