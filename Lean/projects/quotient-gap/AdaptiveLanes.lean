import PrimeLanes
open PrimeLanes
noncomputable section
namespace AdaptiveLanes

def cost (S : Finset ℕ) (w : ℕ → ℕ → ℝ) (q : ℕ) : List ℕ → ℝ
  | [] => 0
  | p :: ps => max (splitCost S w q p) 0 + cost S w (q*p) ps

variable (S : Finset ℕ) (w : ℕ → ℕ → ℝ)

theorem upper (ps : List ℕ) (q : ℕ) :
    max (level S w q - level S w (q * ps.prod)) 0 ≤ cost S w q ps := by
  rw [← telescope]
  induction ps generalizing q with
  | nil => simp [walk,cost]
  | cons p ps ih =>
    rw [walk,cost]
    have h := ih (q*p)
    exact max_le (add_le_add (le_max_left _ _) ((le_max_left _ _).trans h))
      (add_nonneg (le_max_right _ _) ((le_max_right _ _).trans h))

theorem fixed_endpoint (ps rs : List ℕ) (q : ℕ) (h : ps.prod = rs.prod) :
    walk S w q ps = walk S w q rs := by rw [telescope,telescope,h]

theorem adaptive_bound (ps rs : List ℕ) (q : ℕ) (h : ps.prod = rs.prod) (T : ℝ)
    (tail : level S w (q * ps.prod) ≤ T) :
    level S w q ≤ min (cost S w q ps) (cost S w q rs) + T := by
  have a := (le_max_left _ _).trans (upper S w ps q)
  have b := (le_max_left _ _).trans (upper S w rs q)
  rw [← h] at b
  linarith [le_min a b]

theorem best_order (paths : Finset (List ℕ)) (ne : paths.Nonempty) (q m : ℕ)
    (same : ∀ p ∈ paths, List.prod p = m) :
    ∃ p ∈ paths, max (level S w q - level S w (q*m)) 0 ≤ cost S w q p ∧
      ∀ r ∈ paths, cost S w q p ≤ cost S w q r := by
  obtain ⟨p,hp,hm⟩ := Finset.exists_min_image paths (cost S w q) ne
  exact ⟨p,hp,by rw [← same p hp]; exact upper S w p q,hm⟩

theorem noClipping (q : ℕ) (ps : List ℕ) :
    cost S w q ps - cost S (fun i j => -w i j) q ps = walk S w q ps := by
  induction ps generalizing q with
  | nil => simp [walk,cost]
  | cons p ps ih =>
    have neg : splitCost S (fun i j => -w i j) q p = -splitCost S w q p := by
      simp only [splitCost, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split <;> simp
    rw [cost,cost,walk,neg,← ih (q*p)]
    rcases le_total (splitCost S w q p) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring

set_option maxHeartbeats 1000000 in
theorem strict_example :
    cost sites weight 6 [2,3,5,7] = 24/23345 ∧
    cost sites weight 6 [3,2,5,7] = 0 ∧
    walk sites weight 6 [2,3,5,7] = walk sites weight 6 [3,2,5,7] := by
  refine ⟨?_,?_,fixed_endpoint sites weight _ _ _ (by decide)⟩
  all_goals
    obtain ⟨a,b,c⟩ := values
    norm_num [cost,splitCost,sites,weight,a,b,c,Finset.sum_insert,Finset.sum_singleton,max_def]
#print axioms adaptive_bound
#print axioms best_order
#print axioms noClipping
#print axioms strict_example
end AdaptiveLanes

namespace AdaptiveLanes
noncomputable section
def supportBound (S : Finset ℕ) (z : ℕ → ℂ) (m : ℕ) : ℝ :=
  ∑ r ∈ Finset.range m, (∑ i ∈ S, if i % m = r then ‖z i‖ else 0)^2

theorem support_upper (S : Finset ℕ) (z : ℕ → ℂ) (m : ℕ) (hm : 0 < m) :
    level S (cross z) m ≤ supportBound S z m := by
  rw [squares S z m hm]
  unfold supportBound
  apply Finset.sum_le_sum
  intro r _
  apply pow_le_pow_left₀ (norm_nonneg _)
  unfold cell
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  split <;> simp

theorem adaptive_support (S : Finset ℕ) (z : ℕ → ℂ) (q : ℕ)
    (ps rs : List ℕ) (h : ps.prod = rs.prod) (hm : 0 < q * ps.prod) :
    level S (cross z) q ≤ min (cost S (cross z) q ps) (cost S (cross z) q rs)
      + supportBound S z (q * ps.prod) :=
  adaptive_bound S (cross z) ps rs q h _ (support_upper S z _ hm)
#print axioms support_upper
#print axioms adaptive_support
#print axioms upper
#print axioms fixed_endpoint
end
end AdaptiveLanes
