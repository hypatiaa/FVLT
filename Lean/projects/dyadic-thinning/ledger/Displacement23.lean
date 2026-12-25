import Mathlib
open Finset
namespace Disp23
def corr (v : ℕ → ℤ) (N r : ℕ) := ∑ i ∈ range (N-r), v i * v (i+r)
def shifts (H : ℕ) := (Ico H (2*H)).filter Even
def moment (v : ℕ → ℤ) (N H : ℕ) := ∑ r ∈ shifts H, corr v N r ^ 2
def diagonal (v : ℕ → ℤ) (N H : ℕ) :=
  ∑ r ∈ shifts H, ∑ i ∈ range (N-r), (v i * v (i+r))^2
def off (v : ℕ → ℤ) (N H : ℕ) :=
  ∑ r ∈ shifts H, ∑ i ∈ range (N-r), ∑ j ∈ (range (N-r)).erase i,
    v i * v (i+r) * (v j * v (j+r))
theorem expand (v : ℕ → ℤ) (N H : ℕ) :
    moment v N H = diagonal v N H + off v N H := by
  unfold moment diagonal off corr
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  rw [sq, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum, ← add_sum_erase _ _ hi, sq]
theorem size (H : ℕ) : (shifts H).card ≤ H := by
  unfold shifts
  exact (card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)
theorem CS (v : ℕ → ℤ) (N H : ℕ) :
    (∑ r ∈ shifts H, |corr v N r|)^2 ≤ (H : ℤ) * moment v N H := by
  have h := sum_mul_sq_le_sq_mul_sq (shifts H) (fun _ => (1:ℤ)) (fun r => |corr v N r|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast size H) (by positivity))
theorem diagCap (v : ℕ → ℤ) (hv : ∀ i, |v i| ≤ 1) (N H : ℕ) :
    diagonal v N H ≤ (H:ℤ)*N := by
  unfold diagonal
  calc
    _ ≤ ∑ _r ∈ shifts H, (N : ℤ) := by
      apply sum_le_sum
      intro r _
      calc
        _ ≤ ∑ _i ∈ range (N-r), (1:ℤ) := by
          apply sum_le_sum
          intro i _
          have a := abs_le.mp (hv i)
          have b := abs_le.mp (hv (i+r))
          rw [mul_pow]
          exact (mul_le_of_le_one_left (sq_nonneg _) (show v i ^ 2 ≤ 1 by nlinarith)).trans (by nlinarith)
        _ ≤ _ := by simp
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (show ((shifts H).card : ℤ) ≤ H by exact_mod_cast size H) (show (0:ℤ) ≤ N by simp)
theorem tailCap (v : ℕ → ℤ) (hv : ∀ i, |v i| ≤ 1) (N t : ℕ) :
    2 * ∑ r ∈ Ico (N-t) N, |corr v N r| ≤ (t:ℤ)*(t+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases h : t < N
    · have e : Ico (N-(t+1)) N = insert (N-(t+1)) (Ico (N-t) N) := by
        ext r; simp; omega
      have b : |corr v N (N-(t+1))| ≤ (t:ℤ)+1 := by
        unfold corr
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ _i ∈ range (N-(N-(t+1))), (1:ℤ) := by
            apply sum_le_sum
            intro i _
            rw [abs_mul]
            exact (mul_le_of_le_one_left (abs_nonneg _) (hv i)).trans (hv _)
          _ ≤ _ := by simp; omega
      rw [e, sum_insert (by simp; omega)]
      push_cast; nlinarith
    · rw [show N-(t+1)=N-t by omega]
      push_cast; nlinarith
#print axioms expand
#print axioms CS
#print axioms diagCap
#print axioms tailCap
end Disp23
