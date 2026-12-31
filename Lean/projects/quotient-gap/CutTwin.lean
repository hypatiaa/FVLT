import OmegaLocal
open Finset
namespace CutTwin

def K (n a b : ℕ) : ℤ := if 3*n*n < 2*a*b ∧ 2*a*b ≤ 4*n*n then 2 else 1

theorem symmetry (n a b : ℕ) : K n a b = K n b a := by
  unfold K
  rw [show 2*a*b = 2*b*a by ring]

theorem complement (n a c b : ℕ) (hu : 2*a*b ≤ 4*n*n)
    (hl : 3*n*n < 2*c*b) (h : 2*a*b ≤ 3*n*n ↔ 2*c*b ≤ 4*n*n) :
    K n a b + K n c b = 3 := by
  unfold K
  split_ifs <;> omega

theorem witness (b : ℕ) (h : 900 < b) (t : b ≤ 1558)
    (r : b % 6 = 1 ∨ b % 6 = 5) :
    K 900 1019 b + K 900 1361 b = 3 ∧ K 900 1037 b + K 900 1379 b = 3 := by
  constructor <;> apply complement <;> omega

def row (n : ℕ) (s : ℕ → ℤ) (A : Finset ℕ) (b : ℕ) :=
  ∑ a ∈ A, s a * K n a b
def W (n : ℕ) (s : ℕ → ℤ) (A : Finset ℕ) :=
  ∑ b ∈ A, s b * row n s A b

theorem quartet (n a c d e b : ℕ) (s : ℕ → ℤ)
    (hd : [a,c,d,e].Nodup) (hc : s c = s a) (hi : s d = -s a) (he : s e = -s a)
    (h : K n a b + K n c b = K n d b + K n e b) :
    row n s {a,c,d,e} b = 0 := by
  simp at hd
  rcases hd with ⟨⟨u,v,w⟩,⟨x,y⟩,z⟩
  simp [row,u,v,w,x,y,z,hc,hi,he]
  linarith [congrArg (fun k : ℤ => s a*k) h]

theorem addRow (n b : ℕ) (s : ℕ → ℤ) (P U : Finset ℕ) (h : Disjoint P U) :
    row n s (P ∪ U) b = row n s P b + row n s U b := by
  exact sum_union h

theorem swap (n : ℕ) (s : ℕ → ℤ) (P U : Finset ℕ) :
    (∑ b ∈ P, s b * row n s U b) = ∑ b ∈ U, s b * row n s P b := by
  simp only [row, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [symmetry n a b]
  ring

theorem erase (n : ℕ) (s : ℕ → ℤ) (P U : Finset ℕ) (hd : Disjoint P U)
    (hz : ∀ b ∈ P ∪ U, row n s P b = 0) :
    W n s (P ∪ U) = W n s U := by
  unfold W
  have h : (∑ b ∈ P ∪ U, s b * row n s (P ∪ U) b) =
      ∑ b ∈ P ∪ U, s b * row n s U b := by
    apply sum_congr rfl
    intro b hb
    rw [addRow n b s P U hd,hz b hb,zero_add]
  rw [h, sum_union hd, swap]
  have z : (∑ b ∈ U, s b * row n s P b) = 0 := by
    apply sum_eq_zero
    intro b hb
    rw [hz b (mem_union_right _ hb),mul_zero]
  rw [z,zero_add]

theorem stages (m : ℕ) (w : ℕ → ℤ) :
    (∑ i ∈ range m, (w i-w (i+1))) = w 0-w m := by
  exact sum_range_sub' w m

theorem lone (b : ℕ) (h : b % 6 = 1 ∨ b % 6 = 5) (hs : Squarefree b)
    (hn : OmegaLocal.Near 6 113731 b) : False := by
  unfold OmegaLocal.Near at hn
  have t : b = 113725 ∨ b = 113729 ∨ b = 113735 ∨ b = 113737 := by omega
  rcases t with rfl|rfl|rfl|rfl
  · have := Nat.isUnit_iff.mp (hs 5 (by decide))
    omega
  · have := Nat.isUnit_iff.mp (hs 7 (by decide))
    omega
  · have := Nat.isUnit_iff.mp (hs 23 (by decide))
    omega
  · have := Nat.isUnit_iff.mp (hs 13 (by decide))
    omega

theorem exceptionRow (b : ℕ) (h : 100000 < b) (t : b ≤ 173205)
    (r : b % 6 = 1 ∨ b % 6 = 5) (e : b ≠ 131891) :
    K 100000 113731 b + K 100000 151639 b = 3 ∧
    K 100000 113249 b + K 100000 150995 b = 3 := by
  constructor <;> apply complement <;> omega

theorem obstruction :
    K 100000 113731 131891 + K 100000 151639 131891 = 4 ∧
    K 100000 113249 131891 + K 100000 150995 131891 = 3 := by
  decide

theorem afterPass (s : ℕ → ℤ) (U : Finset ℕ)
    (hd : Disjoint ({113731,151639,113249,150995} : Finset ℕ) U)
    (ha : s 113731 = -1) (hc : s 151639 = -1) (hi : s 113249 = 1) (he : s 150995 = 1)
    (hu : ∀ b ∈ U, 100000 < b ∧ b ≤ 173205 ∧ (b % 6 = 1 ∨ b % 6 = 5) ∧ b ≠ 131891) :
    W 100000 s ({113731,151639,113249,150995} ∪ U) = W 100000 s U := by
  apply erase _ _ _ _ hd
  intro b hb
  have v : 100000 < b ∧ b ≤ 173205 ∧ (b % 6 = 1 ∨ b % 6 = 5) ∧ b ≠ 131891 := by
    rcases mem_union.mp hb with h|h
    · simp at h
      omega
    · exact hu b h
  obtain ⟨f,g⟩ := exceptionRow b v.1 v.2.1 v.2.2.1 v.2.2.2
  exact quartet _ _ _ _ _ _ s (by decide) (by omega) (by omega) (by omega) (f.trans g.symm)

theorem fourLone (a b : ℕ)
    (ha : a = 115073 ∨ a = 153427 ∨ a = 113423 ∨ a = 151223)
    (hb : b % 6 = 1 ∨ b % 6 = 5) (hs : Squarefree b)
    (hn : OmegaLocal.Near 2 a b) : False := by
  unfold OmegaLocal.Near at hn
  have t : 5*5 ∣ b := by omega
  have := Nat.isUnit_iff.mp (hs 5 t)
  omega

theorem fourCuts (b : ℕ) (h : 100000 < b) (t : b ≤ 173205)
    (r : b % 6 = 1 ∨ b % 6 = 5) (hs : Squarefree b) :
    K 100000 115073 b + K 100000 153427 b = 3 ∧
    K 100000 113423 b + K 100000 151223 b = 3 := by
  have x : b ≠ 130355 := by
    rintro rfl
    have := Nat.isUnit_iff.mp (hs 29 (by decide))
    omega
  have y : b ≠ 132251 := by
    rintro rfl
    have := Nat.isUnit_iff.mp (hs 7 (by decide))
    omega
  have z : b ≠ 132253 := by
    rintro rfl
    have := Nat.isUnit_iff.mp (hs 11 (by decide))
    omega
  constructor <;> apply complement <;> omega

end CutTwin
#print axioms CutTwin.symmetry
#print axioms CutTwin.complement
#print axioms CutTwin.witness
#print axioms CutTwin.quartet
#print axioms CutTwin.addRow
#print axioms CutTwin.swap
#print axioms CutTwin.erase
#print axioms CutTwin.stages
#print axioms CutTwin.lone
#print axioms CutTwin.exceptionRow
#print axioms CutTwin.obstruction
#print axioms CutTwin.afterPass
#print axioms CutTwin.fourLone
#print axioms CutTwin.fourCuts
