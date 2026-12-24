import Advance
open Finset
namespace WindCap
noncomputable section
set_option maxHeartbeats 1200000
def CoversJumps (F G : ℕ → ℕ) (H : ℕ) (S : Finset ℕ) :=
  ∀ d, d+1 ≤ H → G d < G (d+1) → ∃ s ∈ S, s ≤ d+1 ∧ G (d+1) ≤ F s

def SeparatedJumps (F G : ℕ → ℕ) (H : ℕ) (S : Finset ℕ) :=
  (∀ s ∈ S, 0 < s ∧ s ≤ H ∧ G (s-1) < G s) ∧
  (∀ s ∈ S, ∀ t ∈ S, s < t → F s < G t)

theorem fewest (F G : ℕ → ℕ) (H : ℕ) (S T : Finset ℕ) (mf : Monotone F)
    (sep : SeparatedJumps F G H S) (cov : CoversJumps F G H T) : S.card ≤ T.card := by
  have witness (s : ℕ) (hs : s ∈ S) : ∃ u ∈ T, u ≤ s ∧ G s ≤ F u := by
    obtain ⟨pos,bd,j⟩ := sep.1 s hs
    have k := Nat.sub_add_cancel pos
    exact k ▸ cov (s-1) (by omega) (by simpa only [k] using j)
  choose! f hf using witness
  have diff (s t : ℕ) (hs : s ∈ S) (ht : t ∈ S) (st : s < t) : f s ≠ f t := by
    intro e
    have low := (hf t ht).2.2
    rw [← e] at low
    exact (not_le.mpr (sep.2 s hs t ht st)) (low.trans (mf (hf s hs).2.1))
  apply card_le_card_of_injOn f (fun s hs => (hf s hs).1)
  intro a ha b hb e
  rcases lt_trichotomy a b with l|l|l
  · exact (diff a b ha hb l e).elim
  · exact l
  · exact (diff b a hb ha l e.symm).elim

def GreedyRecord (F G : ℕ → ℕ) (H : ℕ) (S : Finset ℕ) :=
  ∀ s, s ∈ S ↔ 0 < s ∧ s ≤ H ∧ G (s-1) < G s ∧
    ∀ t ∈ S, t < s → F t < G s

theorem greedyOptimal (F G : ℕ → ℕ) (H : ℕ) (S : Finset ℕ) (mf : Monotone F)
    (sel : GreedyRecord F G H S) (ok : ∀ s ∈ S, G s ≤ F s) :
    CoversJumps F G H S ∧ ∀ T, CoversJumps F G H T → S.card ≤ T.card := by
  constructor
  · intro d hd j
    by_cases hs : d+1 ∈ S
    · exact ⟨_,hs,le_rfl,ok _ hs⟩
    by_contra! miss
    exact hs ((sel _).mpr ⟨by omega,hd,by simpa using j,fun t ht lt => miss t ht lt.le⟩)
  · intro T cov
    apply fewest F G H S T mf _ cov
    constructor
    · intro s hs
      obtain ⟨a,b,c,_⟩ := (sel s).mp hs
      exact ⟨a,b,c⟩
    · exact fun s hs t ht lt => ((sel t).mp ht).2.2.2 s hs lt

def available (x r d : ℕ) := classStock x 4 6 r (deadline d 3)
def due (x j r d : ℕ) := 4^(j-4) * classStock x j 6 r d

theorem availableMono (x r : ℕ) : Monotone (available x r) := by
  intro a b ab
  unfold available classStock
  exact sum_le_sum_of_subset (Icc_subset_Icc (le_refl 1) (deadlineMono 3 (by decide) ab))

theorem coverLayer (x j : ℕ)
    (h : ∀ r < 6, ∃ S, CoversJumps (available x r) (due x j r) (ht x) S) :
    funded x j 6 ∧ BaseCharge x j := by
  apply jumpLayer x j 3 (by decide)
  intro r hr d hd up
  obtain ⟨S,cov⟩ := h r hr
  obtain ⟨s,_,le,b⟩ := cov d hd (Nat.mul_lt_mul_of_pos_left up (by positivity))
  exact b.trans (availableMono x r le)
#print axioms fewest
#print axioms greedyOptimal
#print axioms coverLayer
end
end WindCap

namespace WindCap
open Finset
noncomputable section
theorem locateBlock (d : ℕ) (hd : 32 ≤ d) :
    ∃ k a : ℕ, 32 ≤ a ∧ a < 64 ∧ a*2^k ≤ d ∧ d < (a+1)*2^k := by
  let n := Nat.log 2 d
  have upper : d < 2^(n+1) := Nat.lt_pow_succ_log_self (by decide) d
  have lo : 2^n ≤ d := Nat.pow_log_le_self 2 (by omega : d ≠ 0)
  have ge : 5 ≤ n := by
    by_contra! lt
    have u := Nat.pow_le_pow_right (by decide : 0 < 2) (show n+1 ≤ 5 by omega)
    omega
  let k := n-5
  have e : 2^n = 32*2^k := by
    calc
      _ = (2:ℕ)^(5+k) := congrArg ((2:ℕ)^·) (by unfold k;omega)
      _ = _ := by rw [pow_add];rfl
  rw [pow_succ,e] at upper
  rw [e] at lo
  have p : 0 < 2^k := by positivity
  exact ⟨k,d/2^k,(Nat.le_div_iff_mul_le p).mpr lo,
    (Nat.div_lt_iff_lt_mul p).mpr (by omega),Nat.div_mul_le_self _ _,
    (Nat.div_lt_iff_lt_mul p).mp (by omega)⟩

theorem blockTransfer (F G : ℕ → ℕ) (H : ℕ) (mf : Monotone F) (mg : Monotone G)
    (small : ∀ d < 32, G d = 0)
    (test : ∀ k a : ℕ, 32 ≤ a → a < 64 → a*2^k ≤ H →
      G (min H ((a+1)*2^k-1)) ≤ F (a*2^k)) :
    ∀ d ≤ H, G d ≤ F d := by
  intro d le
  by_cases h : d < 32
  · rw [small d h]; exact Nat.zero_le _
  obtain ⟨k,a,l,u,s,t⟩ := locateBlock d (by omega)
  exact (mg (le_min le (by omega))).trans ((test k a l u (s.trans le)).trans (mf s))

theorem fixedJumps (x : ℕ)
    (checks : ∀ r < 6, ∀ k a : ℕ, 32 ≤ a → a < 64 → a*2^k ≤ ht x →
      due x 5 r (min (ht x) ((a+1)*2^k-1)) ≤ available x r (a*2^k)) :
    funded x 5 6 ∧ BaseCharge x 5 := by
  apply jumpLayer x 5 3 (by decide)
  intro r hr d hd _
  have mono : Monotone (due x 5 r) := by
    intro a b le
    unfold due classStock
    exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (Icc_subset_Icc (le_refl 1) le))
  have z (t : ℕ) (ht' : t < 32) : due x 5 r t = 0 := by
    unfold due classStock
    refine mul_eq_zero_of_right _ ?_
    apply sum_eq_zero
    intro i hi
    obtain ⟨p,q⟩ := mem_Icc.mp hi
    simp [fiveEmpty x i p (by omega)]
  exact blockTransfer _ _ _ (availableMono x r) mono z (checks r hr) _ hd
#print axioms locateBlock
#print axioms blockTransfer
#print axioms fixedJumps
end
end WindCap
