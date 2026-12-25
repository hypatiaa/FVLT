import Displacement23
open Finset
namespace Disp23
def shared (v : ℕ → ℤ) (N H : ℕ) :=
  ∑ r ∈ shifts H, ∑ i ∈ range (N-r),
    ∑ j ∈ ((range (N-r)).erase i).filter (fun j => (j = i+r ∨ i = j+r)),
      v i * v (i+r) * (v j * v (j+r))
def four (v : ℕ → ℤ) (N H : ℕ) :=
  ∑ r ∈ shifts H, ∑ i ∈ range (N-r),
    ∑ j ∈ ((range (N-r)).erase i).filter (fun j => ¬ (j = i+r ∨ i = j+r)),
      v i * v (i+r) * (v j * v (j+r))
theorem splitMoment (v : ℕ → ℤ) (N H : ℕ) :
    moment v N H = diagonal v N H + (shared v N H + four v N H) := by
  rw [expand]
  congr 1
  unfold shared four off
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  exact (sum_filter_add_sum_filter_not _ _ _).symm
theorem sharedCap (v : ℕ → ℤ) (hv : ∀ i, |v i| ≤ 1) (N H : ℕ) :
    |shared v N H| ≤ (H:ℤ) * (N*2) := by
  have one (i j : ℕ) : |v i * v j| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hv i)).trans (hv j)
  unfold shared
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _r ∈ shifts H, (N:ℤ)*2 := by
      apply sum_le_sum
      intro r _
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _i ∈ range (N-r), (2:ℤ) := by
          apply sum_le_sum
          intro i _
          refine (abs_sum_le_sum_abs _ _).trans ?_
          let s := ((range (N-r)).erase i).filter (fun j => j = i+r ∨ i = j+r)
          have sub : s ⊆ {i+r,i-r} := by
            intro j hj
            obtain ⟨_,h⟩ := mem_filter.mp hj
            simp only [mem_insert,mem_singleton]
            omega
          have hc : s.card ≤ 2 := (card_le_card sub).trans (by
            exact (card_insert_le _ _).trans (by simp))
          calc
            _ ≤ ∑ _j ∈ s, (1:ℤ) := by
              apply sum_le_sum
              intro j _
              rw [abs_mul]
              exact (mul_le_of_le_one_left (abs_nonneg _) (one i _)).trans (one j _)
            _ ≤ 2 := by simpa using hc
        _ ≤ _ := by simp only [sum_const,card_range,nsmul_eq_mul];omega
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast size H) (by positivity)
theorem reduceFour (v : ℕ → ℤ) (hv : ∀ i, |v i| ≤ 1) (N H : ℕ) :
    |moment v N H - four v N H| ≤ 3*(H:ℤ)*N := by
  have z : 0 ≤ diagonal v N H := by unfold diagonal; positivity
  have a := abs_le.mp (sharedCap v hv N H)
  have b := diagCap v hv N H
  rw [splitMoment, abs_le]; constructor <;> nlinarith
theorem bandCS (v : ℕ → ℤ) (hv : ∀ i, |v i| ≤ 1) (N H : ℕ) (K : ℤ)
    (hk : four v N H ≤ K) :
    (∑ r ∈ shifts H, |corr v N r|)^2 ≤ (H:ℤ)*(3*H*N+K) := by
  apply (CS v N H).trans
  exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (reduceFour v hv N H)).2]) (by positivity)
#print axioms splitMoment
#print axioms sharedCap
#print axioms reduceFour
#print axioms bandCS
end Disp23
