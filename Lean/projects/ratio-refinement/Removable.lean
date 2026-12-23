import Init
namespace Removable
abbrev Row := Nat × Nat
def X (s : List Row) := (s.map (fun r => r.1*r.1)).sum
def Y (s : List Row) := (s.map (fun r => r.2*r.2)).sum
def dot (s : List Row) := (s.map (fun r => r.1*r.2)).sum
def width (m i : Nat) (s : List Row) :=
  let d := m*(2*i+1)
  2*(Nat.sqrt (X s * Y s) - (m*m*X s+i*(i+1)*Y s+d-1)/d)
def gain (m i : Nat) (s : List Row) :=
  let left := s.filter fun r => 2*m*r.1 < (2*i+1)*r.2
  let right := s.filter fun r => (2*i+1)*r.2 ≤ 2*m*r.1
  width m i s - (width (2*m) (2*i) left + width (2*m) (2*i+1) right)
def summary (s : List Row) := (s.length, X s, Y s, width 4 0 s, dot s)
def A : List Row := [(1,5),(1,9),(2,13)]
def B : List Row := [(1,5),(1,5),(2,15)]
def inside (s : List Row) := s.all fun r => 0 < r.1 ∧ 4*r.1 < r.2
theorem twins : inside A = true ∧ inside B = true ∧
    summary A = (3,6,275,32,40) ∧ summary A = summary B ∧
    gain 4 0 A = 28 ∧ gain 4 0 B = 30 := by decide +kernel
theorem impossible (f : (Nat × Nat × Nat × Nat × Nat) → Nat) :
    ¬ (∀ s : List Row, inside s = true → f (summary s) = gain 4 0 s) := by
  obtain ⟨ha,hb,_,eq,ea,eb⟩ := twins
  intro h
  have e := h A ha
  rw [eq,h B hb,ea,eb] at e
  contradiction

-- Fixed-point scores. The chosen score exceeds all the alternatives.
-- An error allowance for each of two bins costs at most twice that allowance.
theorem regret (actualBest predictedBest actualPick predictedPick eps : Nat)
    (h1 : actualBest ≤ predictedBest + eps)
    (h2 : predictedPick ≤ actualPick + eps)
    (choose : predictedBest ≤ predictedPick) :
    actualBest ≤ actualPick + 2*eps := by omega

structure Charge where
  visits : Nat
  removed : Nat
  best : Nat
  score : Nat
  err : Nat
def covered (k : Nat) (t : Charge) :=
  k+2*t.err ≤ t.best ∧ t.best ≤ t.score+2*t.err ∧
  t.score*t.visits ≤ 1000*t.removed
def total (f : Charge → Nat) (ts : List Charge) := (ts.map f).sum
theorem charge (k : Nat) (ts : List Charge) (h : ∀ t ∈ ts, covered k t) :
    k * total Charge.visits ts ≤ 1000 * total Charge.removed ts := by
  induction ts with
  | nil => simp [total]
  | cons t ts ih =>
    obtain ⟨a,b,c⟩ := h t (by simp)
    have first := Nat.le_trans (Nat.mul_le_mul_right t.visits (by omega : k ≤ t.score)) c
    have rest := ih (fun z hz => h z (by simp [hz]))
    simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at rest ⊢
    exact Nat.add_le_add first rest
theorem sufficient (k n x W : Nat) (ts : List Charge) (hk : 0 < k)
    (h : ∀ t ∈ ts, covered k t)
    (tel : total Charge.removed ts ≤ W)
    (budget : k*n + 1000*W ≤ k*x.sqrt) :
    n + total Charge.visits ts ≤ x.sqrt := by
  have := charge k ts h
  apply Nat.le_of_mul_le_mul_left _ hk
  rw [Nat.mul_add]
  omega
end Removable
#print axioms Removable.impossible
#print axioms Removable.sufficient

