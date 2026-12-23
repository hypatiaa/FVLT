import Init
namespace PerRow
-- Empty bins have zero width. Use division-free comparisons.
structure Bin where
  width : Nat
  pop : Nat
def wins (b c : Bin) := b.pop * c.width ≤ c.pop * b.width
def mass (s : List Bin) := (s.map Bin.pop).sum
def width (s : List Bin) := (s.map Bin.width).sum

theorem dominatesAverage (b : Bin) (s : List Bin) (h : ∀ c ∈ s, wins b c) :
    b.pop * width s ≤ mass s * b.width := by
  induction s with
  | nil => simp [width,mass]
  | cons c s ih =>
    have hc := h c (by simp)
    have hs := ih (fun z hz => h z (by simp [hz]))
    simp only [width,mass,List.map_cons,List.sum_cons,Nat.mul_add,Nat.add_mul] at hs ⊢
    exact Nat.add_le_add hc hs

-- A lower price k for the best available width per visit.
theorem price (b c : Bin) (k : Nat) (h : wins b c) (p : 0 < c.pop)
    (hc : k*c.pop ≤ c.width) : k*b.pop ≤ b.width := by
  have e : c.pop*(k*b.pop) = b.pop*(k*c.pop) := by grind
  apply Nat.le_of_mul_le_mul_left _ p
  rw [e]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hc) h

structure Step where
  chosen : Bin
  alternative : Bin
  children : Nat
def ready (k : Nat) (s : Step) :=
  wins s.chosen s.alternative ∧ 0 < s.alternative.pop ∧
  k*s.alternative.pop ≤ s.alternative.width ∧
  2*s.children ≤ s.chosen.width
def visits (ss : List Step) := (ss.map fun s => s.chosen.pop).sum
def gains (ss : List Step) := (ss.map fun s => s.chosen.width - s.children).sum
theorem amortized (ss : List Step) (k : Nat) (h : ∀ s ∈ ss, ready k s) :
    k * visits ss ≤ 2 * gains ss := by
  induction ss with
  | nil => simp [visits,gains]
  | cons s ss ih =>
    obtain ⟨hw,hp,hk,hr⟩ := h s (by simp)
    have hc := price _ _ k hw hp hk
    have hs := ih (fun z hz => h z (by simp [hz]))
    simp only [visits,gains,List.map_cons,List.sum_cons,Nat.mul_add] at hs ⊢
    omega
theorem enough (ss : List Step) (k n x w : Nat) (hk : 0 < k)
    (h : ∀ s ∈ ss, ready k s) (ht : gains ss ≤ w)
    (cap : k*n + 2*w ≤ k*x.sqrt) : n + visits ss ≤ x.sqrt := by
  have := amortized ss k h
  apply Nat.le_of_mul_le_mul_left _ hk
  rw [Nat.mul_add]
  omega
-- A priority rule has no choice on a single active bin.
theorem forced (b : Bin) : wins b b := Nat.le_refl _
theorem stale : wins ⟨10,1⟩ ⟨9,2⟩ ∧ 10 - (6+4) < (9-1 : Nat) := by
  unfold wins
  decide
end PerRow
#print axioms PerRow.dominatesAverage
#print axioms PerRow.enough
