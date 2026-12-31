import Mathlib

namespace FareyRank

theorem narrow (a b c k n : ℤ) (ha : n < a) (lb : n < b) (ub : b < 2*n)
    (lc : n < c) (uc : c < 2*n) (e : a*k = b-c) : b = c := by
  rcases lt_trichotomy k 0 with h|h|h
  · have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show 0 ≤ a by omega)
    nlinarith
  · subst k
    simp at e
    omega
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ a by omega)
    nlinarith

theorem unique (g u v w r s t n : ℤ) (ha : n < g*u)
    (lb : n < g*v) (ub : g*v < 2*n) (lc : n < g*w) (uc : g*w < 2*n)
    (e : u*s-r*v = 1) (f : u*t-r*w = 1) : g*v = g*w := by
  apply narrow _ _ _ (t*v-s*w) n ha lb ub lc uc
  linear_combination g*v*f - g*w*e

theorem middle (a b c k n : ℤ) (la : n < a) (ua : a < 2*n)
    (lb : n < b) (ub : b < 2*n) (lc : n < c) (uc : c < 2*n)
    (oa : Odd a) (ob : Odd b) (oc : Odd c) (e : b*k = a+c) : a+c = 2*b := by
  have lo : 1 < k := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h (show 0 ≤ b by omega)
    nlinarith
  have hi : k < 4 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h (show 0 ≤ b by omega)
    nlinarith
  obtain ⟨i,hi'⟩ := oa
  obtain ⟨j,hj⟩ := ob
  obtain ⟨l,hl⟩ := oc
  interval_cases k <;> omega

theorem progression (g x y z r s t n : ℤ) (la : n < g*x) (ua : g*x < 2*n)
    (lb : n < g*y) (ub : g*y < 2*n) (lc : n < g*z) (uc : g*z < 2*n)
    (oa : Odd (g*x)) (ob : Odd (g*y)) (oc : Odd (g*z))
    (e : x*s-y*r = 1) (f : y*t-s*z = 1) : g*x+g*z = 2*(g*y) := by
  apply middle _ _ _ (x*t-r*z) n la ua lb ub lc uc oa ob oc
  linear_combination g*x*f + g*z*e

theorem independent {ι : Type} (S : Finset ι) (src dst : ι → ℚ) (w : ι → ℝ)
    (rise : ∀ i ∈ S, src i < dst i)
    (uniq : ∀ i ∈ S, ∀ j ∈ S, src i = src j → i = j)
    (balance : ∀ z : ℚ, (∑ i ∈ S, if src i = z then w i else 0) =
      (∑ i ∈ S, if dst i = z then w i else 0)) : ∀ i ∈ S, w i = 0 := by
  classical
  by_contra! h
  let T := S.filter (fun i => w i ≠ 0)
  obtain ⟨j,hj,hne⟩ := h
  have ne : T.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj,hne⟩⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image T src ne
  obtain ⟨hiS,hwi⟩ := Finset.mem_filter.mp hi
  have bal := balance (src i)
  have right : (∑ k ∈ S, if dst k = src i then w k else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    split
    next eq =>
      by_contra hn
      have := hmin k (Finset.mem_filter.mpr ⟨hk,hn⟩)
      linarith [rise k hk]
    next => rfl
  rw [right, Finset.sum_eq_single_of_mem i hiS] at bal
  · exact hwi (by simpa using bal)
  · intro k hk hki
    simp [show src k ≠ src i from fun he => hki (uniq k hk i hiS he)]

theorem chain : 901*151-150*907 = (1 : ℤ) ∧ 907*152-151*913 = (1 : ℤ) ∧
    901+913 = (2 : ℤ)*907 := by
  norm_num

end FareyRank

#print axioms FareyRank.narrow
#print axioms FareyRank.unique
#print axioms FareyRank.middle
#print axioms FareyRank.progression
#print axioms FareyRank.independent
#print axioms FareyRank.chain
