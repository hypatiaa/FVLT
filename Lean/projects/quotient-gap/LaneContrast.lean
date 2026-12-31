import LaneGrid
import FockResidual
open PrimeLanes AdaptiveLanes FockResidual PartnerBand
noncomputable section
namespace LaneContrast

variable (S : Finset ℕ) (z : ℕ → ℂ) (m r : ℕ)

def site (i : ℕ) := if i % m = r then z i else 0
def slot (j : ℕ) := ∑ i ∈ S, if i / m % 6 = j then site z m r i else 0
def mass (j : ℕ) := ∑ i ∈ S, if i / m % 6 = j then ‖site z m r i‖ else 0

theorem sum_slots : ∑ j ∈ Finset.range 6, slot S z m r j = cell S z m r := by
  unfold slot
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem (i / m % 6) (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))]
  · simp [site]
  · intro j _ ne; simp [Ne.symm ne]

theorem dec (x : ℕ → ℂ) :
    ∑ i ∈ Finset.range 6, x i = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := by
  norm_num [Finset.sum_range_succ]

theorem cell_eq :
    ‖cell S z m r‖^2 =
    let x := slot S z m r
    dc (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  rw [← sum_slots, dec]; rfl

theorem slot_le (j : ℕ) : ‖slot S z m r j‖ ≤ mass S z m r j := by
  unfold slot mass
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  split <;> simp

def budget :=
  let x := slot S z m r
  let b := mass S z m r
  best (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    (b 0+b 2+b 4) (b 1+b 3+b 5) ((∑ i ∈ Finset.range 6, ‖x i‖)^2)

theorem local_bound : ‖cell S z m r‖^2 ≤ budget S z m r := by
  rw [cell_eq]
  apply best_valid
  · exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (slot_le S z m r 0) (slot_le S z m r 2))) (slot_le S z m r 4))
  · exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (slot_le S z m r 1) (slot_le S z m r 3))) (slot_le S z m r 5))
  · have h := group_triangle (slot S z m r) 6
    rw [dec] at h
    exact h

def B (a b l : ℕ) (t : ℝ) (ps : List ℕ) :=
  let z := LaneFold.signal l t
  let s := Finset.Ioc a b
  cost s (cross z) 6 ps + ∑ j ∈ Finset.range (6*ps.prod), budget s z (6*ps.prod) j

theorem lane_bound (a b l : ℕ) (t : ℝ) (ps : List ℕ) (hp : 0 < ps.prod) :
    ‖lane l t a b‖^2 ≤ B a b l t ps := by
  rw [← LaneFold.start]
  exact combined (Finset.Ioc a b) (LaneFold.signal l t) 6 ps (6*ps.prod)
    (by positivity) rfl _ (fun j _ => local_bound _ _ _ j)

theorem grid_transfer (K U N : ℕ) (V : ℝ) (v : 0 ≤ V)
    (h : ∀ k : ℕ, k ≤ K → ∀ a b : ℕ, U ≤ a → b ≤ N → a < b → b ≤ 2*a →
      ∀ l : ℕ, l = 1 ∨ l = 5 → ∃ ps : List ℕ, 0 < ps.prod ∧ B a b l k ps ≤ V^2)
    (t : ℝ) (ht : |t| ≤ K) : Source U N t ((1+Real.log 2/2)*V) := by
  apply LaneGrid.grid K U N V v _ t ht
  intro k hk a b ua bn ab cap l hl
  have hk' : k.natAbs ≤ K := by
    have e := abs_le.mp hk
    omega
  obtain ⟨ps,hp,hb⟩ := h k.natAbs hk' a b ua bn ab cap l hl
  have q := (lane_bound a b l k.natAbs ps hp).trans hb
  have e : (k.natAbs:ℝ) = |(k:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]; simp
  rw [e] at q
  rcases le_total 0 (k:ℝ) with g|g
  · rw [abs_of_nonneg g] at q; nlinarith
  · rw [abs_of_nonpos g,LaneGrid.reflect, RCLike.norm_conj] at q; nlinarith
#print axioms lane_bound
#print axioms grid_transfer
end LaneContrast

namespace ContrastCertificate
def osc (t x : ℝ) := Complex.exp (↑(-t*x)*Complex.I)
theorem drift (t s x : ℝ) : ‖osc t x - osc s x‖ ≤ |t-s| *|x| := by
  have e : osc t x - osc s x = osc s x * (osc (t-s) x - 1) := by
    unfold osc
    rw [mul_sub, mul_one, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    ring_nf
  rw [e,norm_mul]
  have h : ‖osc s x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [h,one_mul]
  exact (LaneGrid.chord (-(t-s)*x)).trans (by rw [abs_mul,abs_neg])

def response (S : Finset ℕ) (c : ℕ → ℂ) (x : ℕ → ℝ) (t : ℝ) :=
  ∑ n ∈ S, c n * osc t (x n)

theorem lower (S : Finset ℕ) (c : ℕ → ℂ) (x : ℕ → ℝ) (s t u : ℝ) :
    max 0 (‖response S c x s‖ - |s-t| * ∑ n ∈ S, ‖c n‖ * |x n-u|) ≤ ‖response S c x t‖ := by
  have center (v : ℝ) : ‖response S c x v‖ = ‖response S c (fun i => x i-u) v‖ := by
    have e : response S c (fun i => x i-u) v = response S c x v * osc v (-u) := by
      unfold response
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc]
      unfold osc
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring_nf
    rw [e,norm_mul,show ‖osc v (-u)‖ = 1 from Complex.norm_exp_ofReal_mul_I _,mul_one]
  rw [center s, center t]
  refine max_le (norm_nonneg _) (sub_le_comm.mpr ?_)
  apply (norm_sub_norm_le _ _).trans
  unfold response
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub,norm_mul]
  exact (mul_le_mul_of_nonneg_left (drift s t _) (norm_nonneg _)).trans (by apply le_of_eq; ring)

#print axioms lower
end ContrastCertificate

namespace LaneContrast
def cap (A B T L₂ L₃ : ℝ) :=
  min ((A+B)^2 - max 0 (L₂ - (A-B)^2)) (T - L₂ - L₃)

theorem independent (S : Finset ℕ) (z : ℕ → ℂ) (m r : ℕ)
    (L₂ L₃ : ℝ) :
    let x := slot S z m r
    let w := mass S z m r
    L₂ ≤ q2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) →
    L₃ ≤ q3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) →
    budget S z m r ≤ cap (w 0+w 2+w 4) (w 1+w 3+w 5)
      (6*((w 0)^2+(w 1)^2+(w 2)^2+(w 3)^2+(w 4)^2+(w 5)^2)) L₂ L₃ := by
  intro x w h₂ h₃
  have h (j : ℕ) : energy (x j) ≤ (w j)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (slot_le S z m r j) 2
  unfold budget best cap
  refine (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ?_))
  apply min_le_min
  · exact sub_le_sub_left (max_le_max le_rfl (sub_le_sub_right h₂ _)) _
  · apply sub_le_sub _ h₃
    apply sub_le_sub _ h₂
    unfold total
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add
      (add_le_add (add_le_add (h 0) (h 1)) (h 2)) (h 3)) (h 4)) (h 5)) (by norm_num)

theorem obstruction (v : ℂ) :
    q2 v v v v v v = 0 ∧ q3 v v v v v v = 0 ∧ dc v v v v v v = 36*energy v := by
  simp [q2,q3,tri,dc,energy,show v+v+v+v+v+v = 6*v by ring]
  ring

#print axioms independent
#print axioms obstruction
end LaneContrast

namespace LaneContrast
theorem sampled_lane (a b l : ℕ) (k : ℕ) (ps : List ℕ) (hp : 0 < ps.prod)
    (L₂ L₃ : ℕ → ℝ) :
    let z := LaneFold.signal l k
    let S := Finset.Ioc a b
    let m := 6*ps.prod
    let x := slot S z m
    let w := mass S z m
    (∀ r < m, L₂ r ≤ q2 (x r 0) (x r 1) (x r 2) (x r 3) (x r 4) (x r 5)) →
    (∀ r < m, L₃ r ≤ q3 (x r 0) (x r 1) (x r 2) (x r 3) (x r 4) (x r 5)) →
    ‖lane l k a b‖^2 ≤ cost S (cross z) 6 ps +
      ∑ r ∈ Finset.range m, cap (w r 0+w r 2+w r 4) (w r 1+w r 3+w r 5)
        (6*((w r 0)^2+(w r 1)^2+(w r 2)^2+(w r 3)^2+(w r 4)^2+(w r 5)^2)) (L₂ r) (L₃ r) := by
  intro z S m x w h₂ h₃
  refine (lane_bound a b l k ps hp).trans (add_le_add le_rfl (Finset.sum_le_sum ?_))
  intro r hr
  exact independent S z m r _ _ (h₂ r (Finset.mem_range.mp hr)) (h₃ r (Finset.mem_range.mp hr))
#print axioms sampled_lane
end LaneContrast
