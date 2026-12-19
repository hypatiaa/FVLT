import GarciaFixedHeight

/- Exact prefix-table refinement and interval evaluator soundness. -/
namespace AtlasPairs.SupercharUnconditional.FixedHeight
open Finset

theorem prefix_size (S : ℤ) (e m : ℕ) : (prefixTable S e m).size = m+1 := by
  induction m with
  | zero => simp [prefixTable]
  | succ m ih => simp [prefixTable,ih]

private theorem getD_push_before {a : Array IV} {v : IV} {j : ℕ} (h : j < a.size) :
    (a.push v).getD j zero = a.getD j zero := by
  have hj : j < a.size + 1 := Nat.lt_succ_of_lt h
  simp only [Array.getD, Array.size_push, dite_eq_left hj, dite_eq_left h]
  exact Array.getElem_push_lt h

private theorem getD_push_last (a : Array IV) (v : IV) :
    (a.push v).getD a.size zero = v := by
  simp only [Array.getD, Array.size_push, Nat.lt_succ_self, dite_eq_left]
  exact Array.getElem_push_eq

theorem prefix_at (S : ℤ) (e M j : ℕ) (hj : j ≤ M) :
    (prefixTable S e M).getD j zero = sumI j (fun m => weightIV S (e*m)) := by
  induction M generalizing j with
  | zero => have : j = 0 := by omega
            subst j
            simp [prefixTable,sumI]
  | succ M ih =>
    by_cases h : j ≤ M
    · have hlt : j < (prefixTable S e M).size := by rw [prefix_size]; omega
      rw [prefixTable, getD_push_before hlt]
      exact ih j h
    · have heq : j = M+1 := by omega
      subst j
      have hp := getD_push_last (prefixTable S e M)
        (add ((prefixTable S e M).getD M zero) (weightIV S (e*(M+1))))
      rw [prefix_size] at hp
      rw [prefixTable, hp, sumI, ih M le_rfl]

theorem prefix_real (S : ℤ) (e M j : ℕ) (hj : j ≤ M) :
    Holds S ((prefixTable S e M).getD j zero)
      (∑ m ∈ Icc 1 j, coprimeWeight (e*m)) := by
  rw [prefix_at S e M j hj]
  exact sumI_sound S j _ _ (fun m _ => weight_sound S (e*m))

theorem window_identity (Y e k : ℕ) (hk : 1 ≤ k) (hk₂ : k ≤ 2*(Y/e)-1) :
    dyadicWeightSum Y e k =
      (∑ m ∈ Icc 1 (min k (Y/e)), coprimeWeight (e*m)) -
      (∑ m ∈ Icc 1 (k/2), coprimeWeight (e*m)) := by
  let A := Icc 1 (k/2)
  let B := (Icc 1 (min k (Y/e))).filter (fun m => k < 2*m)
  have hd : k/2 ≤ min k (Y/e) := by omega
  have hpart : Icc 1 (min k (Y/e)) = A ∪ B := by
    ext m
    simp only [A,B,mem_union,mem_filter,mem_Icc]
    omega
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro m ha hb
    simp only [A,B,mem_filter,mem_Icc] at ha hb
    omega
  unfold dyadicWeightSum
  change (∑ m ∈ B, coprimeWeight (e*m)) = _
  rw [hpart,Finset.sum_union hdis]
  change _ = (∑ m ∈ A, _) + (∑ m ∈ B, _) - (∑ m ∈ A, _)
  ring

theorem window_sound (S : ℤ) (Y e k : ℕ) (_he : 1 ≤ e) (_he₂ : e ≤ Y)
    (hk : 1 ≤ k) (hk₂ : k ≤ 2*(Y/e)-1) :
    Holds S (window (prefixTable S e (Y/e)) (Y/e) k) (dyadicWeightSum Y e k) := by
  have hhalf : k/2 ≤ Y/e := by omega
  rw [window_identity Y e k hk hk₂]
  exact sub_sound (prefix_real S e (Y/e) (min k (Y/e)) (min_le_right _ _))
    (prefix_real S e (Y/e) (k/2) hhalf)

theorem replaySound (S : ℤ) : ReplaySound S := ⟨weight_sound S,window_sound S⟩

#print axioms replaySound

end AtlasPairs.SupercharUnconditional.FixedHeight

