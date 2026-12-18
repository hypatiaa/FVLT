import Mathlib

/-! A feasible weighted assignment induces a cut potential. -/

namespace FVLT.HallPotential

open Finset

variable {P N : Type*} [Fintype P] [Fintype N]

omit [Fintype N] in
/-- Each reached supply capacity is credited once, regardless of the number
of selected groups that send flow to it. -/
theorem selected_inflow_le_reached [DecidableEq N] (Q : Finset P) (cell reached : Finset N)
    (supply : N → ℤ) (m : P → N → ℤ)
    (hn : ∀ p n, 0 ≤ m p n) (hcap : ∀ n, (∑ p, m p n) ≤ supply n)
    (hedge : ∀ p ∈ Q, ∀ n ∉ reached, m p n = 0) :
    (∑ n ∈ cell, ∑ p ∈ Q, m p n) ≤ ∑ n ∈ cell ∩ reached, supply n := by
  classical
  have hzero : ∑ n ∈ cell ∩ reached, ∑ p ∈ Q, m p n = ∑ n ∈ cell, ∑ p ∈ Q, m p n := by
    apply sum_subset inter_subset_left
    intro n hncell hnot
    have hnr : n ∉ reached := fun hr => hnot (mem_inter.mpr ⟨hncell, hr⟩)
    exact sum_eq_zero (fun p hp => hedge p hp n hnr)
  rw [← hzero]
  apply sum_le_sum
  intro n _
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ Q) (fun p _ _ => hn p n)).trans (hcap n)

/-- The local charge is bounded by unmatched demand plus net selected flow
out of the cell. A supply vertex appears only in the reached union. -/
theorem local_charge_le [DecidableEq P] [DecidableEq N]
    (Q cellP : Finset P) (cellN reached : Finset N)
    (demand spare : P → ℤ) (supply : N → ℤ) (m : P → N → ℤ)
    (hm : ∀ p n, 0 ≤ m p n) (hs : ∀ p, 0 ≤ spare p)
    (hrow : ∀ p, demand p = spare p + ∑ n, m p n)
    (hcol : ∀ n, (∑ p, m p n) ≤ supply n)
    (hedge : ∀ p ∈ Q, ∀ n ∉ reached, m p n = 0) :
    (∑ p ∈ cellP ∩ Q, demand p) - (∑ n ∈ cellN ∩ reached, supply n) ≤
    (∑ p ∈ cellP, spare p) + (∑ p ∈ cellP ∩ Q, ∑ n, m p n) -
      (∑ n ∈ cellN, ∑ p ∈ Q, m p n) := by
  have hi := selected_inflow_le_reached Q cellN reached supply m hm hcol hedge
  have hd : ∑ p ∈ cellP ∩ Q, demand p =
      (∑ p ∈ cellP ∩ Q, spare p) + (∑ p ∈ cellP ∩ Q, ∑ n, m p n) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun p _ => hrow p)
  have hsub : cellP ∩ Q ⊆ cellP := inter_subset_left
  have hb := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hs p)
  omega

/-- Summing the local potential inequalities leaves just the endpoint term. -/
theorem path_charge_le (q b Φ : ℕ → ℤ) (L : ℕ)
    (h : ∀ j < L, q j ≤ b j + Φ j - Φ (j+1)) :
    (∑ j ∈ range L, q j) ≤ (∑ j ∈ range L, b j) + Φ 0 - Φ L := by
  have ht (n : ℕ) : (∑ j ∈ range n, (Φ j - Φ (j+1))) = Φ 0 - Φ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      omega
  have hs := sum_le_sum (s := range L) (fun j hj => h j (mem_range.mp hj))
  calc
    (∑ j ∈ range L, q j) ≤ ∑ j ∈ range L, (b j + Φ j - Φ (j+1)) := hs
    _ = (∑ j ∈ range L, (b j + (Φ j - Φ (j+1)))) := by
      apply sum_congr rfl
      intro j _
      omega
    _ = (∑ j ∈ range L, b j) + Φ 0 - Φ L := by rw [sum_add_distrib, ht]; omega

#print axioms selected_inflow_le_reached
#print axioms local_charge_le
#print axioms path_charge_le

end FVLT.HallPotential
