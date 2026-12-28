import Partners
import Ledger61
open Finset WindCap Ledger61
namespace Budget61
theorem width {x d n : ℕ} {s : Finset ℕ}
    (hs : s ⊆ members x d n) : n * (s.card - 1) ≤ ht x := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  let a := s.min' h
  let b := s.max' h
  obtain ⟨sa,ca⟩ := mem_filter.mp (hs (min'_mem s h))
  obtain ⟨sb,cb⟩ := mem_filter.mp (hs (max'_mem s h))
  obtain ⟨_,ha⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp sa).1).1
  change a ≤ ht x at ha
  change 6*x/(d*a) = n at ca
  change 6*x/(d*b) = n at cb
  have mid : s ⊆ Icc a b := fun i hi => mem_Icc.mpr ⟨min'_le s i hi, le_max' s i hi⟩
  have count := card_le_card mid
  rw [Nat.card_Icc] at count
  by_cases hz : n = 0
  · simp [hz]
  have hd : 0 < d*a := by
    by_contra! hda
    rw [Nat.eq_zero_of_le_zero hda, Nat.div_zero] at ca
    omega
  have lo := Nat.mul_le_of_le_div _ _ _ cb.ge
  have hi := (Nat.div_lt_iff_lt_mul hd).mp (show 6*x/(d*a) < n+1 by omega)
  have gap : n*b < (n+1)*a := by
    by_contra! hn
    nlinarith [Nat.mul_le_mul_left d hn]
  have ab : a ≤ b := min'_le s b (max'_mem s h)
  have ct : s.card - 1 + a ≤ b := by omega
  nlinarith [Nat.mul_le_mul_left n ct]

/-- r is the shared product with a surviving neighbor divided by the deleted
endpoint's sign, after subtracting the opposite endpoint's incidence.
g records whether the two deleted endpoints themselves share a factor. -/
theorem local_cost {x d n a b : ℕ} {s : Finset ℕ}
    (hs : insert a (insert b s) ⊆ members x d n) (ha : a ∉ s) (hb : b ∉ s)
    (ne : a ≠ b) (r : ℕ → ℤ) (hr : ∀ j ∈ s, |r j| ≤ 1)
    (g : ℤ) (hg : g = 0 ∨ g = 1) (S C : ℤ) :
    let D := 2 * ((∑ j ∈ s, r j) - g)
    (n:ℤ) * |fee S C - fee (S-D) (C+D+2)| ≤ 2 * (ht x : ℤ) := by
  intro D
  have w := width hs
  rw [card_insert_of_notMem (by simp [ne,ha]),card_insert_of_notMem hb] at w
  have w' : (n:ℤ) * (s.card + (1:ℤ)) ≤ ht x := by
    exact_mod_cast (show n * (s.card + 1) ≤ ht x by simpa using w)
  have hw : |∑ j ∈ s, r j| ≤ (s.card : ℤ) := by
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hr).trans (by simp))
  have bound : |fee S C - fee (S-D) (C+D+2)| ≤ 2 * ((s.card:ℤ)+1) := by
    unfold fee
    dsimp [D]
    rw [abs_le] at hw ⊢
    simp only [max_def]
    split_ifs <;> omega
  nlinarith [mul_le_mul_of_nonneg_left bound (Int.natCast_nonneg n)]

theorem total {x : ℕ} {ι : Type} [Fintype ι] (cost : ι → ℤ)
    (once : ι × Fin 2 ↪ ↥(Icc 1 (ht x)))
    (localBound : ∀ i, |cost i| ≤ 2 * (ht x : ℤ)) :
    ∑ i, |cost i| ≤ 3 * (x:ℤ) := by
  have h := Fintype.card_le_of_injective _ once.injective
  simp [Nat.card_Icc] at h
  have hw : Fintype.card ι * 2 * ht x ≤ 3*x :=
    (Nat.mul_le_mul_right _ h).trans (Nat.sqrt_le _)
  refine (sum_le_sum (s := univ) (fun i _ => localBound i)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
  exact_mod_cast hw
#print axioms width
#print axioms local_cost
#print axioms total
end Budget61
