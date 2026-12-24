import Congestion
open Finset
namespace WindCap
noncomputable section
variable {D A : Type} [Fintype D] [Fintype A]

def excess (w : D → A → ℚ) : ℚ :=
  ∑ j, max ((∑ i, w i j) - 1) 0

open scoped Classical in
theorem cutExcess (edge : D → A → Prop) (w : D → A → ℚ)
    (pos : ∀ i j, 0 ≤ w i j) (support : ∀ i j, w i j ≠ 0 → edge i j)
    (pay : ∀ i, 1 ≤ ∑ j, w i j) (s : Finset D) :
    (s.card : ℚ) ≤ ((univ.filter (fun j => ∃ i ∈ s, edge i j)).card : ℚ) + excess w := by
  classical
  let u := (univ : Finset A).filter (fun j => ∃ i ∈ s, edge i j)
  calc
    _ = ∑ _i ∈ s, (1 : ℚ) := by simp
    _ ≤ ∑ i ∈ s, ∑ j, w i j := sum_le_sum (fun i _ => pay i)
    _ = ∑ j ∈ u, ∑ i ∈ s, w i j := by
      rw [sum_comm]
      symm
      apply sum_subset (filter_subset _ _)
      intro j hj hn
      apply sum_eq_zero
      intro i hi
      by_contra nz
      exact hn (mem_filter.mpr ⟨hj,i,hi,support i j nz⟩)
    _ ≤ ∑ j ∈ u, (1 + max ((∑ i, w i j) - 1) 0) := by
      apply sum_le_sum
      intro j _
      apply (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => pos i j)).trans
      linarith [le_max_left ((∑ i, w i j) - 1) (0 : ℚ)]
    _ ≤ (u.card : ℚ) + excess w := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
      exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (subset_univ u)
        (fun _ _ _ => le_max_right _ _))

theorem subunitHall (edge : D → A → Prop) (w : D → A → ℚ)
    (pos : ∀ i j, 0 ≤ w i j) (support : ∀ i j, w i j ≠ 0 → edge i j)
    (pay : ∀ i, 1 ≤ ∑ j, w i j) (small : excess w < 1) :
    ∃ f : D → A, Function.Injective f ∧ ∀ i, edge i (f i) := by
  classical
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective edge).mp
  intro s
  have lt := lt_of_le_of_lt (cutExcess edge w pos support pay s) (add_lt_add_right small _)
  exact Nat.le_of_lt_succ (by exact_mod_cast lt)

theorem potentialFunding (x R : ℕ)
    (cert : ∀ r < 6, ∃ w : Bill x r → Slot x r → ℚ,
      (∀ i j, 0 ≤ w i j) ∧
      (∀ i j, w i j ≠ 0 → allowed R i.val.1 j.val.1) ∧
      (∀ i, 1 ≤ ∑ j, w i j) ∧ excess w < 1) :
    funded x 5 6 ∧ BaseCharge x 5 := by
  classical
  apply pathFunding
  intro r hr
  obtain ⟨w,p,s,a,b⟩ := cert r hr
  obtain ⟨f,inj,h⟩ := subunitHall (fun i j => allowed R i.val.1 j.val.1) w p s a b
  exact (staircases _ _ requests donors).mpr ⟨f,inj,fun i => ⟨(h i).2.1,(h i).2.2.1⟩⟩

#print axioms cutExcess
#print axioms subunitHall
#print axioms potentialFunding
end
end WindCap

namespace WindCap
noncomputable section
variable {D A : Type} [Fintype D] [Fintype A]
-- Ideal rational score update, without integer floors.
def cost (w : D → A → ℚ) (j : A) := max (1/2 : ℚ) (∑ i, w i j)
def divisor (w : D → A → ℚ) (i : D) := ∑ j, w i j / cost w j
def updated (w : D → A → ℚ) (i : D) (j : A) :=
  (w i j / cost w j) / divisor w i

omit [Fintype A] in
theorem costPos (w : D → A → ℚ) (j : A) : 0 < cost w j :=
  lt_of_lt_of_le (by norm_num : (0:ℚ) < 1/2) (le_max_left _ _)

theorem newPeak (w : D → A → ℚ) (pos : ∀ i j, 0 ≤ w i j)
    (b : ℚ) (hb : 0 < b) (avg : ∀ i, b ≤ divisor w i) (j : A) :
    (∑ i, updated w i j) ≤ 1 / b := by
  calc
    _ ≤ ∑ i, (w i j / cost w j) / b := by
      exact Finset.sum_le_sum (fun i _ => div_le_div_of_nonneg_left
        (div_nonneg (pos i j) (costPos w j).le) hb (avg i))
    _ ≤ _ := by
      rw [← Finset.sum_div,← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ hb.le
      exact (div_le_one (costPos w j)).mpr (le_max_right _ _)

theorem peakMonotone (w : D → A → ℚ) (pos : ∀ i j, 0 ≤ w i j)
    (full : ∀ i, ∑ j, w i j = 1)
    (M : ℚ) (hm : 1/2 ≤ M) (bd : ∀ j, ∑ i, w i j ≤ M) (j : A) :
    (∑ i, updated w i j) ≤ M := by
  have p : 0 < M := by linarith
  have avg (i : D) : 1 / M ≤ divisor w i := by
    rw [← full i,Finset.sum_div]
    exact Finset.sum_le_sum (fun k _ =>
      div_le_div_of_nonneg_left (pos i k) (costPos w k) (max_le hm (bd k)))
  simpa using newPeak w pos (1/M) (by positivity) avg j

-- The decrement may depend on the particular finite height.
theorem descentStop (V : ℕ → ℚ) (δ : ℚ) (p : 0 < δ)
    (drop : ∀ n, 1 ≤ V n → V (n+1) + δ ≤ V n) : ∃ n, V n < 1 := by
  by_contra! h
  have bound (n : ℕ) : V n + n*δ ≤ V 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      linarith [drop n (h n)]
  obtain ⟨n,hn⟩ := exists_nat_gt (V 0 / δ)
  linarith [(div_lt_iff₀ p).mp hn,bound n,h n]

-- Two captive tickets on slot A, one flexible ticket with A:B score ratio r.
-- For 0<r≤1 slot B stays at cost 1/2. Slot A costs 2+r/(1+r).
def trapped (r : ℚ) := 1 + r/(1+r)
def shrink (r : ℚ) := r * (1/2) / (2+r/(1+r))
theorem trappedStep (r : ℚ) (p : 0 < r) (u : r ≤ 1) :
    0 < shrink r ∧ shrink r ≤ 1 ∧ 1 < trapped (shrink r) ∧ trapped (shrink r) < trapped r := by
  have a : 0 < shrink r := by unfold shrink; positivity
  have b : shrink r < r := by
    unfold shrink
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [show 0 < r/(1+r) by positivity]
  refine ⟨a,b.le.trans u,?_,?_⟩
  · unfold trapped
    exact lt_add_of_pos_right _ (by positivity)
  · unfold trapped
    apply add_lt_add_right
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith

#print axioms newPeak
#print axioms peakMonotone
#print axioms descentStop
#print axioms trappedStep
end
end WindCap

namespace WindCap
noncomputable section
theorem finiteStop (V : ℕ → ℚ) (finite : (Set.range V).Finite)
    (drop : ∀ n, 1 ≤ V n → V (n+1) < V n) : ∃ n, V n < 1 := by
  classical
  have start : V 0 ∈ finite.toFinset := finite.mem_toFinset.mpr ⟨0,rfl⟩
  obtain ⟨v,hv,least⟩ := finite.toFinset.exists_min_image id ⟨_,start⟩
  obtain ⟨n,rfl⟩ := finite.mem_toFinset.mp hv
  exact ⟨n,lt_of_not_ge (fun h => (not_lt_of_ge (least (V (n+1))
    (finite.mem_toFinset.mpr ⟨n+1,rfl⟩))) (drop n h))⟩

theorem finiteDescentFunding (x R : ℕ)
    (traj : ∀ r < 6, ∃ w : ℕ → Bill x r → Slot x r → ℚ,
      (∀ n i j, 0 ≤ w n i j) ∧
      (∀ n i j, w n i j ≠ 0 → allowed R i.val.1 j.val.1) ∧
      (∀ n i, 1 ≤ ∑ j, w n i j) ∧
      (Set.range (fun n => excess (w n))).Finite ∧
      (∀ n, 1 ≤ excess (w n) → excess (w (n+1)) < excess (w n))) :
    funded x 5 6 ∧ BaseCharge x 5 := by
  apply potentialFunding x R
  intro r hr
  obtain ⟨w,p,s,a,f,d⟩ := traj r hr
  obtain ⟨n,hn⟩ := finiteStop _ f d
  exact ⟨w n,p n,s n,a n,hn⟩
#print axioms costPos
#print axioms finiteStop
#print axioms finiteDescentFunding
end
end WindCap
