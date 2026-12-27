import FilteredPrefixInvolution

open Finset PrimePairSwap Boundary45 Dilation46 FilteredPrefixInvolution

namespace SecondPass46

noncomputable section

/-- Restricted first-hit swap on an arbitrary subset S of okSet n:
    only matches r ∈ S with swapPair ab r when the partner ALSO lies in S.
    Guarantees zero reuse of elements outside S (e.g., pass-1 matched elements). -/
def restrictedSwap (P : List (ℕ × ℕ)) (S : Finset ℕ) (r : ℕ) : ℕ :=
  if r ∈ S then
    match firstHit P r with
    | none => r
    | some ab =>
      let sw := swapPair ab r
      if sw ∈ S then sw else r
  else r

/-- Fixed points (surviving unmatched elements) of restrictedSwap inside S. -/
def restrictedRem (P : List (ℕ × ℕ)) (S : Finset ℕ) : Finset ℕ :=
  S.filter fun r => restrictedSwap P S r = r

lemma restrictedSwap_mem {P : List (ℕ × ℕ)} {S : Finset ℕ} {r : ℕ} (hr : r ∈ S) :
    restrictedSwap P S r ∈ S := by
  unfold restrictedSwap
  rw [ite_eq_left hr]
  cases firstHit P r with
  | none => exact hr
  | some ab =>
    dsimp only
    split_ifs with h
    · exact h
    · exact hr

theorem restrictedSwap_invol {n : ℕ} {P : List (ℕ × ℕ)} {S : Finset ℕ}
    (hv : ValidAdmPairs P) (hS : S ⊆ okSet n) {r : ℕ} (hr : r ∈ S) :
    restrictedSwap P S (restrictedSwap P S r) = r := by
  have hrok : Dilation46.ok r := (mem_filter.mp (hS hr)).2
  cases hhit : firstHit P r with
  | none => simp [restrictedSwap, hr, hhit]
  | some ab =>
    by_cases hmem : swapPair ab r ∈ S
    · have hprops := firstHit_swap_props (validAdm_to_validPairs hv) (ok_to_isLive hrok) hhit
      have h1 : restrictedSwap P S r = swapPair ab r := by
        simp [restrictedSwap, hr, hhit, hmem]
      rw [h1]
      simp [restrictedSwap, hmem, hprops.2.2.1, hprops.2.2.2.1, hr]
    · have h1 : restrictedSwap P S r = r := by
        simp [restrictedSwap, hr, hhit, hmem]
      rw [h1, h1]

/-- Exact opposite-sign cancellation for restrictedSwap on any subset S ⊆ okSet n. -/
theorem restrictedSwap_exact_cancel {n : ℕ} {P : List (ℕ × ℕ)} {S : Finset ℕ}
    (hv : ValidAdmPairs P) (hS : S ⊆ okSet n) :
    ∑ r ∈ S, Dilation46.f r = ∑ r ∈ restrictedRem P S, Dilation46.f r ∧
    |∑ r ∈ S, Dilation46.f r| ≤ (restrictedRem P S).card := by
  have hcancel : ∑ r ∈ S.filter (fun r => restrictedSwap P S r ≠ r), Dilation46.f r = 0 := by
    apply Finset.sum_involution (fun r _ => restrictedSwap P S r)
    · intro r hr
      simp only [mem_filter] at hr
      have hrS := hr.1
      have hne := hr.2
      have hrok : Dilation46.ok r := (mem_filter.mp (hS hrS)).2
      have hswS : restrictedSwap P S r ∈ S := restrictedSwap_mem hrS
      have hswok : Dilation46.ok (restrictedSwap P S r) := (mem_filter.mp (hS hswS)).2
      cases hhit : firstHit P r with
      | none =>
        have : restrictedSwap P S r = r := by simp [restrictedSwap, hrS, hhit]
        exact False.elim (hne this)
      | some ab =>
        by_cases hmem : swapPair ab r ∈ S
        · have h1 : restrictedSwap P S r = swapPair ab r := by
            simp [restrictedSwap, hrS, hhit, hmem]
          rw [h1] at hswok ⊢
          have hprops := firstHit_swap_props (validAdm_to_validPairs hv) (ok_to_isLive hrok) hhit
          have hterm : (term chi (swapPair ab r) : ℝ) = -(term chi r : ℝ) := by
            exact_mod_cast hprops.2.2.2.2
          unfold Dilation46.f
          rw [ite_eq_left hrok, ite_eq_left hswok]
          change (term chi r : ℝ) + (term chi (swapPair ab r) : ℝ) = 0
          linarith
        · have : restrictedSwap P S r = r := by simp [restrictedSwap, hrS, hhit, hmem]
          exact False.elim (hne this)
    · intro r hr _
      exact (mem_filter.mp hr).2
    · intro r hr
      simp only [mem_filter] at hr ⊢
      refine ⟨restrictedSwap_mem hr.1, ?_⟩
      intro heq
      have hinv := restrictedSwap_invol hv hS hr.1
      rw [heq] at hinv
      exact hr.2 hinv
    · intro r hr
      exact restrictedSwap_invol hv hS (mem_filter.mp hr).1
  have hpart : ∑ r ∈ S, Dilation46.f r =
      ∑ r ∈ restrictedRem P S, Dilation46.f r +
      ∑ r ∈ S.filter (fun r => restrictedSwap P S r ≠ r), Dilation46.f r := by
    unfold restrictedRem
    exact (Finset.sum_filter_add_sum_filter_not S (fun r => restrictedSwap P S r = r) Dilation46.f).symm
  have heq : ∑ r ∈ S, Dilation46.f r = ∑ r ∈ restrictedRem P S, Dilation46.f r := by
    rw [hpart, hcancel, add_zero]
  refine ⟨heq, ?_⟩
  rw [heq]
  calc |∑ r ∈ restrictedRem P S, Dilation46.f r|
      ≤ ∑ r ∈ restrictedRem P S, |Dilation46.f r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ restrictedRem P S, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro r _
        unfold Dilation46.f
        split_ifs
        · change |(term chi r : ℝ)| ≤ 1
          unfold term
          split_ifs
          · rw [abs_mul]
            have h1 : |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
            have h2 : |(chi.val r : ℝ)| ≤ 1 := by
              change |(res (r % 5) : ℝ)| ≤ 1
              unfold res
              split_ifs <;> norm_num
            nlinarith [abs_nonneg (ArithmeticFunction.moebius r : ℝ), abs_nonneg (chi.val r : ℝ)]
          · norm_num
        · norm_num
    _ = (restrictedRem P S).card := by simp

/-- Exact strip-width obstruction for same-strip second-pass swaps:
    if r and r' both lie in the (a,b)-leak strip (n*a/b, n] and are linked by a swap
    r' * c = r * d with 0 < d, then necessarily a * d < b * c (i.e. d/c < b/a).
    Any pair (c,d) with b*c ≤ a*d is unconditionally blocked from matching inside the strip. -/
theorem same_strip_ratio_obstruction {n a b c d r r' : ℕ}
    (hd : 0 < d) (hr' : r' ≤ n)
    (hleak : n * a < r * b) (hswap : r' * c = r * d) :
    a * d < b * c := by
  have h1 : n * (a * d) < (r * d) * b := by
    have := Nat.mul_lt_mul_of_pos_right hleak hd
    linarith
  have h2 : (r * d) * b ≤ n * (b * c) := by
    rw [← hswap]
    have := Nat.mul_le_mul_right (b * c) hr'
    linarith
  have h3 : n * (a * d) < n * (b * c) := lt_of_lt_of_le h1 h2
  exact Nat.lt_of_mul_lt_mul_left h3

/-- Two-pass disjoint cancellation bound on Dilation46.F n with zero reuse of pass-1 matched elements. -/
theorem two_pass_disjoint_cancel (n : ℕ) (P1 P2 : List (ℕ × ℕ))
    (hv1 : ValidAdmPairs P1) (hv2 : ValidAdmPairs P2) :
    Dilation46.F n =
      ∑ r ∈ prefixUnhit P1 n, Dilation46.f r +
      ∑ r ∈ restrictedRem P2 (prefixLeak P1 n), Dilation46.f r ∧
    |Dilation46.F n| ≤ (prefixUnhit P1 n).card + (restrictedRem P2 (prefixLeak P1 n)).card := by
  have h1 := prefixSwap_exact_cancel P1 hv1 n
  have hsub : prefixLeak P1 n ⊆ okSet n := Finset.filter_subset _ _
  have h2 := restrictedSwap_exact_cancel hv2 hsub
  have hF : Dilation46.F n =
      ∑ r ∈ prefixUnhit P1 n, Dilation46.f r +
      ∑ r ∈ restrictedRem P2 (prefixLeak P1 n), Dilation46.f r := by
    rw [h1.2.1, h2.1]
  refine ⟨hF, ?_⟩
  rw [hF]
  have hu : |∑ r ∈ prefixUnhit P1 n, Dilation46.f r| ≤ (prefixUnhit P1 n).card := by
    calc |∑ r ∈ prefixUnhit P1 n, Dilation46.f r|
        ≤ ∑ r ∈ prefixUnhit P1 n, |Dilation46.f r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ prefixUnhit P1 n, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro r _; unfold Dilation46.f
          split_ifs
          · change |(term chi r : ℝ)| ≤ 1
            unfold term
            split_ifs
            · rw [abs_mul]
              have h1' : |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 := by
                exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
              have h2' : |(chi.val r : ℝ)| ≤ 1 := by
                change |(res (r % 5) : ℝ)| ≤ 1; unfold res; split_ifs <;> norm_num
              nlinarith [abs_nonneg (ArithmeticFunction.moebius r : ℝ), abs_nonneg (chi.val r : ℝ)]
            · norm_num
          · norm_num
      _ = (prefixUnhit P1 n).card := by simp
  calc |∑ r ∈ prefixUnhit P1 n, Dilation46.f r + ∑ r ∈ restrictedRem P2 (prefixLeak P1 n), Dilation46.f r|
      ≤ |∑ r ∈ prefixUnhit P1 n, Dilation46.f r| + |∑ r ∈ restrictedRem P2 (prefixLeak P1 n), Dilation46.f r| :=
        abs_add_le _ _
    _ ≤ (prefixUnhit P1 n).card + (restrictedRem P2 (prefixLeak P1 n)).card := by
        rw [← h2.1]
        exact add_le_add hu h2.2

end
end SecondPass46
