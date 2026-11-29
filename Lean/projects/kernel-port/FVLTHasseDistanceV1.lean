import FVLTHasseGraphV1

/-! Kernel I.7: shortest-path distance from the unit equals Omega.
Reachability and a walk of exactly that length are proved explicitly. -/
namespace FVLT.HasseDistanceV1
open DivisorAtlasV1 OmegaV1 HasseGraphV1

theorem exists_unit_walk {N : ℕ} [NeZero N] (d : Divisor N) :
    ∃ w : (graph N).Walk ⊥ d, w.length = rank d := by
  have aux : ∀ n : ℕ, ∀ e : Divisor N, e.val=n →
      ∃ w : (graph N).Walk ⊥ e, w.length=rank e := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro e he
      by_cases h1 : e.val=1
      · have hb : e=(⊥ : Divisor N) := Divisor.ext h1
        subst e
        exact ⟨.nil,by simp⟩
      · obtain ⟨a,ha,hm⟩ := prime_predecessor e h1
        obtain ⟨w,hw⟩ := ih a.val (by simpa [he] using ha) a rfl
        have hadj : (graph N).Adj a e := Or.inl hm
        refine ⟨w.append hadj.toWalk,?_⟩
        rw [SimpleGraph.Walk.length_append,hw]
        have hr := primeMove_rank_succ (NeZero.ne N) a e hm
        simpa using hr.symm
  exact aux d.val d rfl

theorem unit_reachable {N : ℕ} [NeZero N] (d : Divisor N) :
    (graph N).Reachable ⊥ d := by
  obtain ⟨w,_⟩ := exists_unit_walk d
  exact ⟨w⟩

theorem all_reachable {N : ℕ} [NeZero N] (d e : Divisor N) :
    (graph N).Reachable d e := (unit_reachable d).symm.trans (unit_reachable e)

theorem distance_from_unit {N : ℕ} [NeZero N] (d : Divisor N) :
    (graph N).dist ⊥ d = omega d.val := by
  apply le_antisymm
  · obtain ⟨w,hw⟩ := exists_unit_walk d
    have h := (graph N).dist_le w
    simpa [hw,rank] using h
  · obtain ⟨w,hw⟩ := (unit_reachable d).exists_walk_length_eq_dist
    have h := unit_walk_lower_bound d w
    simpa [hw,rank] using h

theorem exists_unit_geodesic {N : ℕ} [NeZero N] (d : Divisor N) :
    ∃ w : (graph N).Walk ⊥ d, w.IsPath ∧ w.length=omega d.val := by
  obtain ⟨w,hw⟩ := exists_unit_walk d
  refine ⟨w,?_,hw⟩
  apply w.isPath_of_length_eq_dist
  rw [distance_from_unit]
  exact hw

theorem distance_to_unit {N : ℕ} [NeZero N] (d : Divisor N) :
    (graph N).dist d ⊥ = omega d.val := by
  rw [SimpleGraph.dist_comm,distance_from_unit]

end FVLT.HasseDistanceV1
