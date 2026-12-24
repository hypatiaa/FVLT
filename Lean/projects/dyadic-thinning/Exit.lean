import Adaptive
open Finset
namespace WindCap.Exit
variable {D J : Type} [Fintype D] [Fintype J]

-- A per-incidence ceiling error of at most one, summed over incident bills.
theorem protect (s k t H U V d : ℕ) (ph : 0 < H) (p : 0 < s) (ht : t ≤ k)
    (load : s*V ≤ k*U+s*d) (reserve : t*U+s*d ≤ s*H) :
    t ≤ clipScore H V k := by
  unfold clipScore
  refine le_trans ?_ (le_max_right _ _)
  apply (Nat.le_div_iff_mul_le (by omega : 0 < max H V)).mpr
  rcases le_total V H with h|h
  · rw [max_eq_left h]; exact Nat.mul_le_mul_right _ ht
  rw [max_eq_right h]
  apply Nat.le_of_mul_le_mul_left _ p
  have a := Nat.mul_le_mul_left t load
  have b := Nat.mul_le_mul_left k reserve
  have c := Nat.mul_le_mul_right (s*d) ht
  nlinarith only [a,b,c]

theorem rounded (s k : ℕ) (u v : D → ℕ)
    (h : ∀ i, s*v i ≤ k*u i + s) :
    s*(∑ i, v i) ≤ k*(∑ i, u i) + s*Fintype.card D := by
  simpa [sum_add_distrib,← Finset.mul_sum,mul_comm] using sum_le_sum (s:=univ) (fun i _ => h i)

theorem dilute (a b c : ℚ) (ha : 0<a) (hb : 0<b) (hc : b<c) :
    a/c < a/b := div_lt_div_of_pos_left ha hb hc

theorem drops (w v : D → J → ℚ)
    (safe : ∀ j, (∑ i, v i j) ≤ 1 ∨ ∀ i, v i j ≤ w i j)
    (exit : ∃ j, 1 < ∑ i, w i j ∧ (∀ i, v i j ≤ w i j) ∧ ∃ i, v i j < w i j) :
    excess v < excess w := by
  unfold excess
  apply sum_lt_sum
  · intro j _
    rcases safe j with h|h
    · exact max_le (le_trans (sub_nonpos.mpr h) (le_max_right _ _)) (le_max_right _ _)
    exact max_le_max (sub_le_sub_right (sum_le_sum fun i _ => h i) _) le_rfl
  obtain ⟨j,h,a,i,b⟩ := exit
  refine ⟨j,mem_univ _,?_⟩
  have lt : (∑ i, v i j) < ∑ i, w i j :=
    sum_lt_sum (fun i _ => a i) ⟨i,mem_univ _,b⟩
  exact lt_of_lt_of_le (max_lt (sub_lt_sub_right lt _) (sub_pos.mpr h)) (le_max_left _ _)
#print axioms protect
#print axioms rounded
#print axioms dilute
#print axioms drops
end WindCap.Exit
namespace WindCap.Exit
open Finset
variable {D J : Type} [Fintype D] [Fintype J]
-- One bill per unit, a positive coefficient on each permitted edge.
def flow (a : D → J → ℚ) (s : J → ℚ) (i : D) (j : J) :=
    a i j*s j / ∑ k, a i k*s k

theorem shared (a : D → J → ℚ) (s t : J → ℚ)
    (pos : ∀ i j, 0 ≤ a i j) (base : ∀ i, 0 < ∑ k, a i k*s k)
    (grow : ∀ j, s j ≤ t j)
    (safe : ∀ j, (∑ i, flow a t i j) ≤ 1 ∨ (s j = 1 ∧ t j = 1))
    (link : ∃ j i k, 1 < ∑ d, flow a s d j ∧ s j = 1 ∧
      0 < a i j ∧ 0 < a i k ∧ s k < t k) :
    excess (flow a t) < excess (flow a s) := by
  have mono (i : D) (k : J) := mul_le_mul_of_nonneg_left (grow k) (pos i k)
  have le (j : J) (h : s j = 1) (g : t j = 1) (i : D) :
      flow a t i j ≤ flow a s i j := by
    unfold flow
    rw [h,g,mul_one]
    exact div_le_div_of_nonneg_left (pos i j) (base i) (sum_le_sum fun k _ => mono i k)
  obtain ⟨j,i,k,overload,h,p,q,r⟩ := link
  have noninc (l : J) := (safe l).imp_right fun hg => le l hg.1 hg.2
  by_cases stop : (∑ d, flow a t d j) ≤ 1
  · unfold excess
    apply sum_lt_sum
    · intro l _
      rcases noninc l with b|b
      · exact max_le ((sub_nonpos.mpr b).trans (le_max_right _ _)) (le_max_right _ _)
      exact max_le_max (sub_le_sub_right (sum_le_sum fun d _ => b d) _) le_rfl
    exact ⟨j,mem_univ _,by rw [max_eq_right (sub_nonpos.mpr stop)];exact lt_of_lt_of_le (sub_pos.mpr overload) (le_max_left _ _)⟩
  have g := ((safe j).resolve_left stop).2
  apply drops _ _ noninc
  refine ⟨j,overload,le j h g,i,?_⟩
  unfold flow
  rw [g,h,mul_one]
  exact dilute _ _ _ p (base i) (sum_lt_sum (fun l _ => mono i l)
    ⟨k,mem_univ _,mul_lt_mul_of_pos_left r q⟩)
#print axioms shared
end WindCap.Exit
