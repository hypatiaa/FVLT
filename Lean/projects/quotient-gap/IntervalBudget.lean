import Folded
open PrimeLanes AdaptiveLanes FockResidual PartnerBand LaneContrast ArithmeticFunction
noncomputable section
namespace IntervalBudget

def bill (a b l k : ℕ) (ps : List ℕ) (R : ℕ → ℝ) :=
  cost (Finset.Ioc a b) (cross (LaneFold.signal l k)) 6 ps +
    ∑ r ∈ Finset.range (6*ps.prod), R r

theorem accounting (a b l k : ℕ) (ps : List ℕ) (hp : 0 < ps.prod) (R : ℕ → ℝ) :
    let S := Finset.Ioc a b
    let z := LaneFold.signal l k
    let m := 6*ps.prod
    bill a b l k ps R = ‖lane l k a b‖^2 +
      cost S (fun i j => -cross z i j) 6 ps +
      ∑ r ∈ Finset.range m, (R r - ‖cell S z m r‖^2) := by
  intro S z m
  have h := AdaptiveLanes.noClipping S (cross z) 6 ps
  rw [telescope,squares S z (6*ps.prod) (by positivity)] at h
  rw [← LaneFold.start, Finset.sum_sub_distrib]
  change cost S (cross z) 6 ps + _ = level S (cross z) 6 + _ + _
  unfold m
  linarith

def certified (a b l k : ℕ) (ps : List ℕ) (R : ℕ → ℝ) :=
  ∀ r ∈ Finset.range (6*ps.prod),
    ‖cell (Finset.Ioc a b) (LaneFold.signal l k) (6*ps.prod) r‖^2 ≤ R r

theorem grid (K U N : ℕ) (V : ℝ) (v : 0 ≤ V)
    (h : ∀ k : ℕ, k ≤ K → ∀ a b : ℕ, U ≤ a → b ≤ N → a < b → b ≤ 2*a →
      ∀ l : ℕ, l = 1 ∨ l = 5 → ∃ ps : List ℕ, ∃ R : ℕ → ℝ,
      0 < ps.prod ∧ certified a b l k ps R ∧ bill a b l k ps R ≤ V^2)
    (t : ℝ) (ht : |t| ≤ K) : Source U N t ((1+Real.log 2/2)*V) := by
  apply LaneGrid.grid K U N V v _ t ht
  intro k hk a b ua bn ab cap l hl
  have hk' : k.natAbs ≤ K := by
    have e := abs_le.mp hk
    omega
  obtain ⟨ps,R,hp,hr,hb⟩ := h k.natAbs hk' a b ua bn ab cap l hl
  have q : ‖lane l k.natAbs a b‖^2 ≤ V^2 := by
    rw [← LaneFold.start]
    exact (combined (Finset.Ioc a b) (LaneFold.signal l k.natAbs) 6 ps (6*ps.prod)
      (by positivity) rfl R hr).trans hb
  have e : (k.natAbs:ℝ) = |(k:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]; simp
  rw [e] at q
  rcases le_total 0 (k:ℝ) with g|g
  · rw [abs_of_nonneg g] at q; nlinarith
  · rw [abs_of_nonpos g,LaneGrid.reflect,RCLike.norm_conj] at q; nlinarith

theorem pair :
    ‖lane 1 0 7680 7687‖^2 > (199/100:ℝ) * (1/7681^2 + 1/7687^2) := by
  have e : Finset.Ioc 7680 7687 = ({7681,7682,7683,7684,7685,7686,7687} : Finset ℕ) := by decide
  have p : Nat.Prime 7681 := by norm_num
  have q : Nat.Prime 7687 := by norm_num
  unfold lane
  rw [e]
  norm_num [Finset.sum_insert,TypeTwo.mark,moebius_apply_prime p,moebius_apply_prime q,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
#print axioms accounting
#print axioms grid
#print axioms pair
end IntervalBudget

namespace IntervalBudget
def pairDiag : ℝ := 1/7681^2 + 1/7687^2

set_option maxHeartbeats 2000000 in
theorem pair_residual :
    level (Finset.Ioc 7680 7687) (cross (LaneFold.signal 1 0)) 1260 = pairDiag := by
  have e : Finset.Ioc 7680 7687 = ({7681,7682,7683,7684,7685,7686,7687} : Finset ℕ) := by decide
  have p : Nat.Prime 7681 := by norm_num
  have q : Nat.Prime 7687 := by norm_num
  rw [e]
  norm_num [level,Finset.sum_insert,cross,LaneFold.signal,TypeTwo.mark,moebius_apply_prime p,
    moebius_apply_prime q,pairDiag, Complex.div_re, Complex.div_im, Complex.normSq_apply]

theorem forced_cost (ps : List ℕ) (hp : ps.prod = 210) :
    99/100 * pairDiag <
      cost (Finset.Ioc 7680 7687) (cross (LaneFold.signal 1 0)) 6 ps := by
  have h := (le_max_left _ _).trans (upper (Finset.Ioc 7680 7687)
    (cross (LaneFold.signal 1 0)) ps 6)
  rw [hp,show 6*(210:ℕ) = 1260 by decide,pair_residual] at h
  have p : ‖lane 1 0 7680 7687‖^2 > (199/100:ℝ) * pairDiag := pair
  rw [← LaneFold.start] at p
  change (199/100:ℝ)*pairDiag < level (Finset.Ioc 7680 7687) (cross (LaneFold.signal 1 0)) 6 at p
  linarith
#print axioms pair_residual
#print axioms forced_cost
end IntervalBudget

namespace IntervalBudget
theorem folded_certificate (a b l k : ℕ) (ps : List ℕ) (U L₂ L₃ L₆ : ℕ → ℝ) :
    let S := Finset.Ioc a b
    let z := LaneFold.signal l k
    let m := 6*ps.prod
    let x := slot S z m
    (∀ r < m, total (x r 0) (x r 1) (x r 2) (x r 3) (x r 4) (x r 5) ≤ U r) →
    (∀ r < m, L₂ r ≤ q2 (x r 0) (x r 1) (x r 2) (x r 3) (x r 4) (x r 5)) →
    (∀ r < m, L₃ r ≤ q3 (x r 0) (x r 1) (x r 2) (x r 3) (x r 4) (x r 5)) →
    (∀ r < m, L₆ r ≤ q6 (x r 0) (x r 1) (x r 2) (x r 3) (x r 4) (x r 5)) →
    certified a b l k ps (fun r => min (budget S z m r) (U r-L₂ r-L₃ r-L₆ r)) := by
  intro S z m x hu h₂ h₃ h₆ r hr
  refine le_min (local_bound _ _ _ _) ?_
  rw [cell_eq]
  have h := Finset.mem_range.mp hr
  exact Folded.residual _ _ _ _ _ _ _ _ _ _ (hu r h) (h₂ r h) (h₃ r h) (h₆ r h)
#print axioms folded_certificate
end IntervalBudget
