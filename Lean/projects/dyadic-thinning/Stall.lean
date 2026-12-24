import Potential
open Finset
namespace WindCap
noncomputable section
variable {D A : Type} [Fintype D] [Fintype A]

-- H is the integer half-unit. U is an upper load in units of 1/(2H).
def clipScore (H U s : ℕ) := max 1 (s * H / max H U)

theorem clip_le (H U s : ℕ) (p : 0 < H) (q : 0 < s) : clipScore H U s ≤ s := by
  unfold clipScore
  refine max_le q ?_
  have a := Nat.mul_le_mul_left s (le_max_left H U)
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < max H U)).mpr
    (by rw [Nat.succ_mul];omega))

theorem clip_fixed (H U s : ℕ) (p : 0 < H) (q : 0 < s) :
    clipScore H U s = s ↔ s = 1 ∨ U ≤ H := by
  constructor
  · intro e
    by_contra! h
    have lt : s*H/max H U < s := (Nat.div_lt_iff_lt_mul (by omega)).mpr
      (Nat.mul_lt_mul_of_pos_left (by omega) q)
    unfold clipScore at e
    omega
  · rintro (rfl|le)
    · exact le_antisymm (clip_le H U 1 p q) (le_max_left _ _)
    · simp [clipScore,max_eq_left le,Nat.mul_div_cancel _ p];omega

def floorV (w : D → A → ℚ) (s : A → ℕ) :=
  ∑ j, if s j = 1 then max ((∑ i, w i j) - 1) 0 else 0

theorem fixedFloor (w : D → A → ℚ) (s U : A → ℕ) (H : ℕ)
    (p : 0 < H) (q : ∀ j, 0 < s j)
    (upper : ∀ j, (2*(H:ℚ))*(∑ i, w i j) ≤ U j)
    (fixed : ∀ j, clipScore H (U j) (s j) = s j) : excess w = floorV w s := by
  unfold excess floorV
  apply sum_congr rfl
  intro j _
  split
  · rfl
  · rename_i ne
    have u : (U j : ℚ) ≤ H := by
      exact_mod_cast ((clip_fixed _ _ _ p (q j)).mp (fixed j)).resolve_left ne
    have hp : (0:ℚ) < H := by positivity
    apply max_eq_right
    nlinarith [upper j]

theorem reachFixed (H : ℕ) (p : 0 < H) (s U : ℕ → A → ℕ)
    (q : ∀ n j, 0 < s n j)
    (step : ∀ n j, s (n+1) j = clipScore H (U n j) (s n j)) :
    ∃ n, ∀ j, clipScore H (U n j) (s n j) = s n j := by
  let P := fun n => ∑ j, s n j
  have ne : ∃ z, ∃ n, P n = z := ⟨_,0,rfl⟩
  classical
  obtain ⟨n,hn⟩ := Nat.find_spec ne
  have min : P n ≤ P (n+1) := hn.le.trans (Nat.find_min' ne ⟨n+1,rfl⟩)
  refine ⟨n,fun j => ?_⟩
  by_contra h
  have le (k : A) : s (n+1) k ≤ s n k := by
    rw [step]
    exact clip_le _ _ _ p (q n k)
  apply (not_lt_of_ge min)
  exact sum_lt_sum (fun k _ => le k)
    ⟨j,mem_univ _,lt_of_le_of_ne (le j) (by rw [step];exact h)⟩

theorem floorFunding (x R H : ℕ) (p : 0 < H)
    (cert : ∀ r < 6, ∃ (s U : ℕ → Slot x r → ℕ) (w : ℕ → Bill x r → Slot x r → ℚ),
      (∀ n j, 0 < s n j) ∧
      (∀ n j, s (n+1) j = clipScore H (U n j) (s n j)) ∧
      (∀ n i j, 0 ≤ w n i j) ∧
      (∀ n i j, w n i j ≠ 0 → allowed R i.val.1 j.val.1) ∧
      (∀ n i, 1 ≤ ∑ j, w n i j) ∧
      (∀ n j, (2*(H:ℚ))*(∑ i, w n i j) ≤ U n j) ∧
      (∀ n, (∀ j, s (n+1) j = s n j) → floorV (w n) (s n) < 1)) :
    funded x 5 6 ∧ BaseCharge x 5 := by
  apply potentialFunding x R
  intro r hr
  obtain ⟨s,U,w,q,step,pos,supp,pay,upper,f⟩ := cert r hr
  obtain ⟨n,fix⟩ := reachFixed H p s U q step
  refine ⟨w n,pos n,supp n,pay n,?_⟩
  rw [fixedFloor _ _ _ H p (q n) (upper n) fix]
  exact f n (fun j => (step n j).trans (fix j))
#print axioms clip_le
#print axioms clip_fixed
#print axioms fixedFloor
#print axioms reachFixed
#print axioms floorFunding
end
end WindCap
