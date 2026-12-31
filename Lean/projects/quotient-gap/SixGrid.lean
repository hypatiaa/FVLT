import LaneGrid
import FockResidual
open PrimeLanes AdaptiveLanes FockResidual PartnerBand
noncomputable section
namespace SixGrid

def slot (S : Finset ℕ) (z : ℕ → ℂ) (r i : ℕ) :=
  ∑ n ∈ S, if n%1260 = r ∧ n/1260%6 = i then z n else 0

theorem address (n r i : ℕ) (hr : r < 1260) (hi : i < 6) :
    (n%1260 = r ∧ n/1260%6 = i) ↔ n%7560 = r+1260*i := by
  omega

theorem unique (n r i s j : ℕ)
    (a : n%1260 = r ∧ n/1260%6 = i) (b : n%1260 = s ∧ n/1260%6 = j) :
    r = s ∧ i = j := by
  exact ⟨a.1.symm.trans b.1,a.2.symm.trans b.2⟩

theorem fine (S : Finset ℕ) (z : ℕ → ℂ) (r i : ℕ) (hr : r < 1260) (hi : i < 6) :
    slot S z r i = cell S z 7560 (r+1260*i) := by
  simp only [slot,cell,address _ r i hr hi]

theorem fold (S : Finset ℕ) (z : ℕ → ℂ) (r : ℕ) :
    cell S z 1260 r = ∑ i ∈ Finset.range 6, slot S z r i := by
  unfold cell slot
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_eq_single_of_mem (n/1260%6) (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))]
  · simp
  · intro i _ ne
    simp [Ne.symm ne]

def charge (x : ℕ → ℂ) :=
  best (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    (‖x 0‖+‖x 2‖+‖x 4‖) (‖x 1‖+‖x 3‖+‖x 5‖)
    ((∑ i ∈ Finset.range 6, ‖x i‖)^2)

theorem valid (x : ℕ → ℂ) : energy (∑ i ∈ Finset.range 6, x i) ≤ charge x := by
  have g := group_triangle x 6
  have e : ∑ i ∈ Finset.range 6, x i = x 0+x 1+x 2+x 3+x 4+x 5 := by
    simp [Finset.sum_range_succ]
  rw [e] at g ⊢
  apply best_valid _ _ _ _ _ _ _ _ _ _ _ g
  · exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  · exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

theorem exactBinary (x y : ℂ) :
    (‖x‖+‖y‖)^2 - max 0 (energy (x-y) - (‖x‖-‖y‖)^2) = energy (x+y) := by
  have e : energy (x+y) + energy (x-y) = 2*(energy x + energy y) := by
    simp only [energy,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
    ring
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  unfold energy at *
  rw [max_eq_right (by linarith : 0 ≤ ‖x-y‖^2 - (‖x‖-‖y‖)^2)]
  linarith

theorem exactBest (a b c d e f : ℂ) (G : ℝ) (hg : dc a b c d e f ≤ G) :
    best a b c d e f ‖a+c+e‖ ‖b+d+f‖ G = dc a b c d e f := by
  apply le_antisymm _ (best_valid _ _ _ _ _ _ _ _ _ le_rfl le_rfl hg)
  unfold best
  apply le_trans (min_le_right _ _)
  apply le_trans (min_le_right _ _)
  apply le_trans (min_le_right _ _)
  apply le_trans (min_le_left _ _)
  rw [show q2 a b c d e f = energy ((a+c+e)-(b+d+f)) by unfold q2; congr 1; ring,exactBinary]
  exact le_of_eq (by unfold dc; congr 1; ring)

theorem cellBound (S : Finset ℕ) (z : ℕ → ℂ) (r : ℕ) :
    ‖cell S z 1260 r‖^2 ≤ charge (slot S z r) := by
  rw [fold]
  exact valid _

def fee (S : Finset ℕ) (z : ℕ → ℂ) (ps : List ℕ) :=
  cost S (cross z) 6 ps + ∑ r ∈ Finset.range 1260, charge (slot S z r)

def slack (S : Finset ℕ) (z : ℕ → ℂ) :=
  ∑ r ∈ Finset.range 1260, (charge (slot S z r) - ‖cell S z 1260 r‖^2)

theorem accounting (S : Finset ℕ) (z : ℕ → ℂ) (ps : List ℕ) (endpt : 6*ps.prod = 1260) :
    fee S z ps = level S (cross z) 6 +
      cost S (fun i j => -cross z i j) 6 ps + slack S z := by
  have e := noClipping S (cross z) 6 ps
  rw [telescope,endpt,squares S z 1260 (by decide)] at e
  rw [fee,slack,Finset.sum_sub_distrib]
  linarith

theorem slackPos (S : Finset ℕ) (z : ℕ → ℂ) : 0 ≤ slack S z := by
  exact Finset.sum_nonneg fun r _ => sub_nonneg.mpr (cellBound S z r)

theorem floorEnergy (S : Finset ℕ) (z : ℕ → ℂ) (ps : List ℕ) :
    level S (cross z) 1260 ≤ fee S z ps := by
  rw [squares _ _ _ (by decide),fee]
  exact (Finset.sum_le_sum fun r _ => cellBound S z r).trans
    (le_add_of_nonneg_left ((le_max_right _ _).trans (upper _ _ _ _)))

theorem actual (a b r : ℕ) (t : ℝ) :
    level (Finset.Ioc a b) (cross (LaneFold.signal r t)) 6 = ‖lane r t a b‖^2 := by
  exact LaneFold.start a b r t

theorem laneBound (a b r : ℕ) (t : ℝ) (ps : List ℕ) (endpt : 6*ps.prod = 1260) :
    ‖lane r t a b‖^2 ≤ fee (Finset.Ioc a b) (LaneFold.signal r t) ps := by
  rw [← actual]
  exact combined _ _ 6 ps 1260 (by decide) endpt _ (fun i _ => cellBound _ _ i)

def checks (U N : ℕ) (t V : ℝ) :=
  ∀ a b : ℕ, U ≤ a → b ≤ N → a < b → b ≤ 2*a →
    ∀ r : ℕ, r = 1 ∨ r = 5 → ∃ ps : List ℕ, 6*ps.prod = 1260 ∧
      fee (Finset.Ioc a b) (LaneFold.signal r t) ps ≤ V^2

theorem sampled (U N : ℕ) (t V : ℝ) (v : 0 ≤ V) (c : checks U N t V) :
    Source U N t V := by
  intro a b l h ab cap r hr
  obtain ⟨ps,hp,e⟩ := c a b l h ab cap r hr
  nlinarith [(laneBound a b r t ps hp).trans e]

theorem band (K U N : ℕ) (V : ℝ) (v : 0 ≤ V)
    (samples : ∀ k : ℕ, k ≤ K → checks U N k V) (t : ℝ) (ht : |t| ≤ K) :
    Source U N t ((1+Real.log 2/2)*V) := by
  apply LaneGrid.grid K U N V v _ t ht
  intro k hk a b ua bn ab cap r hr
  have l : k.natAbs ≤ K := by
    have e := abs_le.mp hk
    omega
  have w := sampled U N _ V v (samples k.natAbs l) a b ua bn ab cap r hr
  have eq : (k.natAbs:ℝ) = |(k:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    simp
  rw [eq] at w
  rcases le_total 0 (k:ℝ) with h|h
  · rwa [abs_of_nonneg h] at w
  · rwa [abs_of_nonpos h,LaneGrid.reflect,Complex.norm_conj] at w

theorem disjointSum (a b r : ℕ) (t : ℝ) :
    lane r t a b = ∑ i ∈ Finset.range 1260, ∑ j ∈ Finset.range 6,
      slot (Finset.Ioc a b) (LaneFold.signal r t) i j := by
  simp_rw [← fold]
  unfold cell
  rw [Finset.sum_comm]
  unfold lane
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_eq_single_of_mem (n%1260) (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))]
  · rw [ite_eq_left rfl]; rfl
  · intro i _ ne
    simp [Ne.symm ne]

theorem direct (a b r : ℕ) (t : ℝ) (B : ℕ → ℝ) (V : ℝ)
    (h : ∀ i ∈ Finset.range 1260,
      charge (slot (Finset.Ioc a b) (LaneFold.signal r t) i) ≤ (B i)^2)
    (pos : ∀ i ∈ Finset.range 1260, 0 ≤ B i)
    (budget : (∑ i ∈ Finset.range 1260, B i) ≤ V) :
    ‖lane r t a b‖ ≤ V := by
  rw [disjointSum]
  apply (norm_sum_le _ _).trans
  apply le_trans _ budget
  apply Finset.sum_le_sum
  intro i hi
  have e := (valid _).trans (h i hi)
  unfold energy at e
  nlinarith [pos i hi]

theorem witnessLane : ‖lane 5 0 18 36‖^2 < (1/18:ℝ)^2 := by
  have e : lane 5 0 18 36 = ((∑ d ∈ sites, term d : ℝ) : ℂ) := by
    rw [← PrimeLanes.support,Finset.sum_filter,Complex.ofReal_sum,lane]
    apply Finset.sum_congr rfl
    intro d _
    unfold term TypeTwo.mark
    split <;> simp
  rw [e,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  obtain ⟨x,y,z⟩ := values
  norm_num [sites,x,y,z]

theorem witnessFloor (ps : List ℕ) :
    (1/18:ℝ)^2 < fee (Finset.Ioc 18 36) (LaneFold.signal 5 0) ps := by
  apply lt_of_lt_of_le _ (floorEnergy _ _ ps)
  rw [squares _ _ _ (by decide)]
  have sub : sites ⊆ Finset.range 1260 := by
    intro d hd
    simp [sites] at hd
    simp
    omega
  apply lt_of_lt_of_le _ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _))
  have e (d : ℕ) (h : d ∈ sites) :
      cell (Finset.Ioc 18 36) (LaneFold.signal 5 0) 1260 d = (term d : ℂ) := by
    rw [← PrimeLanes.support,Finset.mem_filter] at h
    unfold cell
    rw [Finset.sum_eq_single_of_mem d h.1]
    · have l := Finset.mem_Ioc.mp h.1
      rw [ite_eq_left (Nat.mod_eq_of_lt (by omega))]
      simp [LaneFold.signal,term,TypeTwo.mark,h.2]
    · intro i hi ne
      have l := Finset.mem_Ioc.mp hi
      simp [Nat.mod_eq_of_lt (show i < 1260 by omega),ne]
  obtain ⟨x,y,z⟩ := values
  have ee := e 23 (by simp [sites])
  have ff := e 29 (by simp [sites])
  have gg := e 35 (by simp [sites])
  norm_num [sites,ee,ff,gg,Complex.norm_real,Real.norm_eq_abs,sq_abs,x,y,z]

def signed (S : Finset ℕ) (z : ℕ → ℂ) (ps : List ℕ) :=
  walk S (cross z) 6 ps + ∑ r ∈ Finset.range 1260, charge (slot S z r)

def omitted (x : ℕ → ℂ) := q6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

theorem signedCost (S : Finset ℕ) (z : ℕ → ℂ) (ps : List ℕ) (h : 6*ps.prod = 1260) :
    signed S z ps = level S (cross z) 6 + slack S z := by
  rw [signed,telescope,h,squares S z 1260 (by decide),slack,Finset.sum_sub_distrib]
  ring

theorem defect (x : ℕ → ℂ) :
    charge x - energy (∑ i ∈ Finset.range 6, x i) ≤ omitted x := by
  have e : ∑ i ∈ Finset.range 6, x i = x 0+x 1+x 2+x 3+x 4+x 5 := by
    simp [Finset.sum_range_succ]
  rw [e,sub_le_iff_le_add]
  unfold charge best
  apply le_trans (min_le_right _ _)
  apply le_trans (min_le_right _ _)
  apply le_trans (min_le_right _ _)
  apply le_trans (min_le_right _ _)
  have v := six (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  unfold dc at v
  unfold omitted
  linarith

theorem slackCap (S : Finset ℕ) (z : ℕ → ℂ) :
    slack S z ≤ ∑ r ∈ Finset.range 1260, omitted (slot S z r) := by
  apply Finset.sum_le_sum
  intro i _
  rw [fold]
  exact defect _

theorem shortExact (S : Finset ℕ) (z : ℕ → ℂ) (small : ∀ n ∈ S, n < 1260) :
    slack S z = 0 := by
  apply le_antisymm _ (slackPos S z)
  apply Finset.sum_nonpos
  intro i _
  have zero (j : ℕ) (h : j ≠ 0) : slot S z i j = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [Nat.div_eq_of_lt (small n hn),Ne.symm h]
  rw [sub_nonpos,fold]
  apply le_trans (min_le_left _ _)
  simp [Finset.sum_range_succ,zero _ (by decide : 1 ≠ 0),zero _ (by decide : 2 ≠ 0),
    zero _ (by decide : 3 ≠ 0),zero _ (by decide : 4 ≠ 0),zero _ (by decide : 5 ≠ 0)]

theorem repair (ps : List ℕ) (h : 6*ps.prod = 1260) :
    signed (Finset.Ioc 18 36) (LaneFold.signal 5 0) ps < (1/18:ℝ)^2 := by
  rw [signedCost _ _ _ h,actual,shortExact _ _ (by
    intro n hn
    have l := (Finset.mem_Ioc.mp hn).2
    omega),add_zero]
  exact witnessLane

theorem signedBand (K U N : ℕ) (V : ℝ) (v : 0 ≤ V)
    (samples : ∀ k : ℤ, |k| ≤ (K:ℤ) → ∀ a b : ℕ, U ≤ a → b ≤ N → a < b → b ≤ 2*a →
      ∀ r : ℕ, r = 1 ∨ r = 5 → ∃ ps : List ℕ, 6*ps.prod = 1260 ∧
        signed (Finset.Ioc a b) (LaneFold.signal r k) ps ≤ V^2)
    (t : ℝ) (ht : |t| ≤ K) : Source U N t ((1+Real.log 2/2)*V) := by
  apply LaneGrid.grid K U N V v _ t ht
  intro k hk a b ua bn ab cap r hr
  obtain ⟨ps,hp,h⟩ := samples k hk a b ua bn ab cap r hr
  rw [signedCost _ _ _ hp,actual] at h
  have z := slackPos (Finset.Ioc a b) (LaneFold.signal r k)
  nlinarith

end SixGrid
#print axioms SixGrid.signedBand
#print axioms SixGrid.signedCost
#print axioms SixGrid.defect
#print axioms SixGrid.slackCap
#print axioms SixGrid.shortExact
#print axioms SixGrid.repair
#print axioms SixGrid.disjointSum
#print axioms SixGrid.direct
#print axioms SixGrid.witnessLane
#print axioms SixGrid.witnessFloor
#print axioms SixGrid.cellBound
#print axioms SixGrid.accounting
#print axioms SixGrid.slackPos
#print axioms SixGrid.floorEnergy
#print axioms SixGrid.actual
#print axioms SixGrid.laneBound
#print axioms SixGrid.sampled
#print axioms SixGrid.band
#print axioms SixGrid.address
#print axioms SixGrid.unique
#print axioms SixGrid.fine
#print axioms SixGrid.fold
#print axioms SixGrid.valid
#print axioms SixGrid.exactBinary
#print axioms SixGrid.exactBest
