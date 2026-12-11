import GarciaFixedHeightRefinement

namespace AtlasPairs.SupercharUnconditional.FixedHeight

private theorem add_assoc_iv (a b c : IV) : add (add a b) c = add a (add b c) := by
  cases a; cases b; cases c
  simp [add, add_assoc]

private theorem add_zero_iv (a : IV) : add a zero = a := by
  cases a
  simp [add, zero]

private theorem sumI_add (f : ℕ → IV) (a b : ℕ) :
    sumI (a+b) f = add (sumI a f) (sumI b (fun j => f (a+j))) := by
  induction b with
  | zero => simp [sumI, add_zero_iv]
  | succ b ih =>
      change add (sumI (a+b) f) (f (a+b+1)) =
        add (sumI a f) (add (sumI b (fun j => f (a+j))) (f (a+(b+1))))
      rw [ih, add_assoc_iv, Nat.add_assoc]

def intervalBlock (f : ℕ → IV) (start len : ℕ) : IV :=
  sumI len (fun j => f (start+j))

private theorem intervalBlock_append (f : ℕ → IV) (start a b : ℕ) :
    intervalBlock f start (a+b) =
      add (intervalBlock f start a) (intervalBlock f (start+a) b) := by
  simp only [intervalBlock, sumI_add, Nat.add_assoc]

/-- Each block starts immediately after its predecessor and checks both endpoints. -/
def BlocksAgree (f : ℕ → IV) : ℕ → List (ℕ × IV) → Prop
  | _, [] => True
  | start, (len, value) :: rest =>
      intervalBlock f start len = value ∧ BlocksAgree f (start+len) rest

def blockLength : List (ℕ × IV) → ℕ
  | [] => 0
  | (len, _) :: rest => len + blockLength rest

def blockTotal : List (ℕ × IV) → IV
  | [] => zero
  | (_, value) :: rest => add value (blockTotal rest)

theorem blockTotal_eq (f : ℕ → IV) (parts : List (ℕ × IV)) (start : ℕ)
    (h : BlocksAgree f start parts) :
    intervalBlock f start (blockLength parts) = blockTotal parts := by
  induction parts generalizing start with
  | nil => rfl
  | cons block rest ih =>
      obtain ⟨len, value⟩ := block
      obtain ⟨hc, hr⟩ := h
      simp only [blockLength, blockTotal, intervalBlock_append, hc, ih _ hr]

theorem eval_eq_blocks (S : ℤ) (Y : ℕ) (parts : List (ℕ × IV))
    (hY : blockLength parts = Y) (h : BlocksAgree (layer S Y) 0 parts) :
    eval S Y = blockTotal parts := by
  have hh := blockTotal_eq (layer S Y) parts 0 h
  rw [hY] at hh
  simpa only [intervalBlock, Nat.zero_add, eval] using hh

#print axioms eval_eq_blocks

end AtlasPairs.SupercharUnconditional.FixedHeight
