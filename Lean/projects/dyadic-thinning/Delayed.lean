import UniformSplit

def gap (v : List Int) : Int :=
  let w := v.filter (· != 0)
  let n := w.length / 2
  let d := (w.take n).sum - (w.drop n).sum
  if n = 0 then 0 else d*d

def net (v : List Int) : Int := raw v + gap v

theorem netRow (v : List Int) : raw v ≤ net v ∧ net v ≤ phase v := by
  constructor
  · unfold net gap
    dsimp only
    split
    · simp
    · exact Int.le_add_of_nonneg_right (sq _)
  · unfold net gap phase
    dsimp only
    split
    · have h := rowBound v
      unfold pos phase at h
      dsimp only at h
      rename_i hn
      simp only [hn, ↓reduceIte] at h
      omega
    · let w := v.filter (· != 0)
      let n := w.length / 2
      have he := congrArg List.sum (List.take_append_drop n w)
      rw [List.sum_append] at he
      have eq := he.trans (trim v).1
      unfold raw
      rw [← eq]
      exact netAlgebra _ _ _
where
  netAlgebra (l r q : Int) :
      (l+r)*(l+r)-q+(l-r)*(l-r) ≤ Int.ofNat (2*l*l+2*r*r-q).toNat := by
    have he : (l+r)*(l+r)-q+(l-r)*(l-r) = 2*l*l+2*r*r-q := by grind
    rw [he]
    change 2*l*l+2*r*r-q ≤ (↑(2*l*l+2*r*r-q).toNat : Int)
    omega

def delayed (x : Nat) := (total net x).toNat

theorem delayedBounds (x : Nat) : T x ≤ delayed x ∧ delayed x ≤ P x := by
  have a := monoTotal raw net (fun v => (netRow v).1) x
  have b := monoTotal net phase (fun v => (netRow v).2) x
  unfold T delayed P
  rw [actual]
  omega

theorem netSum (x : Nat) : total net x = B x + total gap x := by
  rw [actual]
  unfold total
  induction rows x with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    unfold net
    omega

theorem delayedTransfer (h : Uniform delayed) : Uniform T :=
  down (fun x => (delayedBounds x).1) h

#print axioms netRow
#print axioms netSum
#print axioms delayedBounds
#print axioms delayedTransfer
