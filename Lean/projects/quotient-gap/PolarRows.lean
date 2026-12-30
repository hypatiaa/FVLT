import Mathlib

namespace PolarRows

-- A row stores its weight and its signed extra contribution above the diagonal.
abbrev Row := ℤ × ℤ
def mass (w : List Row) := (w.map Prod.fst).sum
def strip (w : List Row) := (w.map Prod.snd).sum
def diag (w : List Row) := (w.map fun z => z.1 ^ 2).sum
def read (t : ℤ) : List Row → ℤ
  | [] => 0
  | z :: w => (z.1 * mass w + z.2 + t)^2 + read t w
def swing (w : List Row) := read 1 w - read (-1) w
def target (k : ℤ) (w : List Row) := mass w ^ 2 + k + 2*strip w

theorem step (z : Row) (w : List Row) :
    swing (z :: w) = 4*(z.1 * mass w + z.2) + swing w := by
  simp only [swing,read]
  ring

theorem global_read (w : List Row) :
    swing w = 2*(mass w ^ 2 - diag w + 2*strip w) := by
  induction w with
  | nil => simp [mass,diag,strip,swing,read]
  | cons z w ih =>
    rw [step,ih]
    simp [mass,diag,strip]
    ring

theorem diagonal (k : ℤ) (w : List Row) :
    2*target k w = 2*(diag w + k) + swing w := by
  rw [global_read]
  unfold target
  ring

theorem budget (c k : ℤ) (w : List Row) :
    |target k w| ≤ c ↔
    -2*c - 2*(diag w + k) ≤ swing w ∧ swing w ≤ 2*c - 2*(diag w + k) := by
  have h := diagonal k w
  rw [abs_le]
  omega

theorem balanced_pair (s p q : ℤ) (v w : List Row)
    (hs : s^2 = 1) (hv : mass v = 0) :
    s * mass (v ++ ((-s,q) :: w)) + p + (-s * mass w + q) = -1 + p + q := by
  unfold mass at *
  simp [hv]
  linear_combination -hs

theorem remove_pair (s p q : ℤ) (u v w : List Row) (hs : s^2 = 1) :
    swing (u ++ ((s,p) :: (v ++ ((-s,q) :: w)))) =
      swing (u ++ v ++ w) + 4*(-1+p+q) := by
  rw [global_read,global_read]
  simp [mass,strip,diag]
  linear_combination -4*hs

-- Removing an opposite pair preserves the other stored strip charges.
-- The lists record positions, with no assumption that equal values are identical sites.
inductive Peel : List Row → List Row → ℕ → ℤ → Prop where
  | stop (w) : Peel w w 0 0
  | take (s p q : ℤ) (u v w rest : List Row) (j : ℕ) (b : ℤ)
      (unit : s^2 = 1) (later : Peel (u ++ v ++ w) rest j b) :
      Peel (u ++ ((s,p) :: (v ++ ((-s,q) :: w)))) rest (j+1) (b+p+q)

theorem ledger {w rest : List Row} {j : ℕ} {b : ℤ} (h : Peel w rest j b) :
    swing w = swing rest + 4*(b-j) := by
  induction h with
  | stop => simp
  | take s p q u v w rest j b hs _ ih =>
    rw [remove_pair s p q u v w hs,ih]
    push_cast
    ring

theorem owners {w rest : List Row} {j : ℕ} {b : ℤ} (h : Peel w rest j b) :
    w.length = rest.length + 2*j ∧ diag w = diag rest + 2*j ∧ mass w = mass rest := by
  induction h with
  | stop => simp
  | take s p q u v w rest j b hs _ ih =>
    simp [diag,mass,hs] at ih ⊢
    omega

theorem residual {w rest : List Row} {j : ℕ} {b : ℤ} (h : Peel w rest j b)
    (k : ℤ) :
    target k w = mass rest ^ 2 + k + 2*(b + strip rest) := by
  have e := diagonal k w
  rw [ledger h,global_read,(owners h).2.1] at e
  linarith

theorem coherent (n : ℕ) :
    target 0 (List.replicate n ((1,0) : Row)) = (n:ℤ)^2 := by
  simp [target,mass,strip,List.map_replicate,List.sum_replicate]

theorem obstruction (c : ℕ) :
    ∃ w : List Row, (∀ z ∈ w, z.1 = 1 ∧ z.2 = 0) ∧
      (c:ℤ)*w.length < target 0 w := by
  refine ⟨List.replicate (c+1) (1,0), ?_, ?_⟩
  · intro z hz
    obtain rfl := (List.mem_replicate.mp hz).2
    exact ⟨rfl,rfl⟩
  · rw [coherent,List.length_replicate]
    push_cast
    nlinarith

end PolarRows

#print axioms PolarRows.step
#print axioms PolarRows.global_read
#print axioms PolarRows.diagonal
#print axioms PolarRows.budget
#print axioms PolarRows.balanced_pair
#print axioms PolarRows.remove_pair
#print axioms PolarRows.ledger
#print axioms PolarRows.owners
#print axioms PolarRows.residual
#print axioms PolarRows.coherent
#print axioms PolarRows.obstruction
