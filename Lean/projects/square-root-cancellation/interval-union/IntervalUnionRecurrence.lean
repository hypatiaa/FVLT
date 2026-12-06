import Mathlib

/-! Ordered interval-union optimization, with a second state requiring a strip
positive. The inputs are the scores and index bounds of the ordered scan. -/

namespace FVLT.IntervalUnion

abbrev Score := WithBot ℤ
abbrev Profile := Bool → Score
abbrev Component := ℕ × ℕ

structure Input where
  /-- Positions before the interval starting at this index may use this prefix. -/
  past : ℕ → ℕ
  /-- First position in the gap-free block containing this endpoint. -/
  first : ℕ → ℕ
  left : ℕ → ℤ
  right : ℕ → ℤ
  strip : ℕ → Bool
  past_le : ∀ i, past i ≤ i

def Input.touches (d : Input) (i j : ℕ) : Bool :=
  (List.range (j + 1)).any fun k => decide (i ≤ k) && d.strip k

theorem Input.touches_eq_true (d : Input) (i j : ℕ) :
    d.touches i j = true ↔ ∃ k ∈ Finset.Icc i j, d.strip k = true := by
  simp [Input.touches, List.any_eq_true, Finset.mem_Icc, and_assoc, and_left_comm]

def Input.weight (d : Input) (i j : ℕ) : ℤ := d.left i + d.right j

def ofCounts (past first leftCount rightCount : ℕ → ℕ) (strip : ℕ → Bool)
    (past_le : ∀ i, past i ≤ i) : Input where
  past := past
  first := first
  left i := (leftCount i : ℤ) - i
  right j := (j : ℤ) + 1 - rightCount j
  strip := strip
  past_le := past_le

theorem ofCounts_weight (past first leftCount rightCount : ℕ → ℕ)
    (strip : ℕ → Bool) (past_le : ∀ i, past i ≤ i) (i j : ℕ) :
    (ofCounts past first leftCount rightCount strip past_le).weight i j =
      (j : ℤ) - i + 1 - ((rightCount j : ℤ) - leftCount i) := by
  unfold Input.weight ofCounts
  ring

/-- A union is listed from its latest component back to its earliest. -/
inductive Legal (d : Input) : ℕ → List Component → Prop
  | nil (n : ℕ) : Legal d n []
  | cons {n i j : ℕ} {earlier : List Component}
      (lo : d.first j ≤ i) (ordered : i ≤ j) (within : j < n)
      (prev : Legal d (d.past i) earlier) : Legal d n ((i, j) :: earlier)

theorem Legal.mono {d : Input} {n m : ℕ} {u : List Component}
    (h : Legal d n u) (hnm : n ≤ m) : Legal d m u := by
  cases h with
  | nil => exact .nil m
  | cons lo ordered within prev => exact .cons lo ordered (within.trans_le hnm) prev

def unionScore (d : Input) : List Component → ℤ
  | [] => 0
  | (i, j) :: earlier => unionScore d earlier + d.weight i j

def hasStrip (d : Input) : List Component → Bool
  | [] => false
  | (i, j) :: earlier => d.touches i j || hasStrip d earlier

def meets (d : Input) (required : Bool) (u : List Component) : Prop :=
  required = true → hasStrip d u = true

theorem meets_cons (d : Input) (required : Bool) (i j : ℕ) (u : List Component) :
    meets d required ((i, j) :: u) ↔ meets d (required && !d.touches i j) u := by
  cases required <;> cases h : d.touches i j <;> simp [meets, hasStrip, h]

def emptyProfile : Profile
  | false => (0 : ℤ)
  | true => ⊥

def candidate (d : Input) (j : ℕ) (old : ∀ k < j + 1, Profile)
    (required : Bool) (i : Fin (j + 1)) : Score :=
  if d.first j ≤ i.val then
    old (d.past i.val) ((d.past_le i.val).trans_lt i.isLt) (required && !d.touches i.val j)
      + (d.weight i.val j : Score)
  else ⊥

def step (d : Input) (j : ℕ) (old : ∀ k < j + 1, Profile) : Profile :=
  fun required => max (old j (Nat.lt_succ_self j) required)
    (Finset.univ.sup (candidate d j old required))

def solve (d : Input) (n : ℕ) : Profile :=
  match n with
  | 0 => emptyProfile
  | j + 1 => step d j (fun k _ => solve d k)
termination_by n
decreasing_by assumption

def Upper (d : Input) (n : ℕ) (required : Bool) (bound : Score) : Prop :=
  ∀ u, Legal d n u → meets d required u → (unionScore d u : Score) ≤ bound

private theorem add_int_le_iff (a bound : Score) (w : ℤ) :
    a + (w : Score) ≤ bound ↔ a ≤ bound + ((-w : ℤ) : Score) := by
  constructor
  · intro h
    simpa only [add_assoc, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero, add_zero] using
      (add_le_add_left h ((-w : ℤ) : Score))
  · intro h
    simpa only [add_assoc, ← WithBot.coe_add, neg_add_cancel, WithBot.coe_zero, add_zero] using
      (add_le_add_left h (w : Score))

/-- The two prefix scores are exactly the least upper bounds of legal unions
in the unrestricted and strip-required modes. -/
theorem solve_le_iff (d : Input) (n : ℕ) (required : Bool) (bound : Score) :
    solve d n required ≤ bound ↔ Upper d n required bound := by
  induction n using Nat.strong_induction_on generalizing required bound with
  | h n ih =>
    cases n with
    | zero =>
      rw [solve]
      cases required
      · change (0 : Score) ≤ bound ↔ _
        constructor
        · intro hz u hu hm
          cases hu with
          | nil => simpa [unionScore] using hz
          | cons _ _ within _ => exact (Nat.not_lt_zero _ within).elim
        · intro hu
          simpa [unionScore] using hu [] (.nil 0) (by simp [meets])
      · change (⊥ : Score) ≤ bound ↔ _
        constructor
        · intro _ u hu hm
          cases hu with
          | nil => simp [meets, hasStrip] at hm
          | cons _ _ within _ => exact (Nat.not_lt_zero _ within).elim
        · intro _
          exact bot_le
    | succ j =>
      rw [solve, step, max_le_iff, Finset.sup_le_iff]
      constructor
      · rintro ⟨skip, put⟩ u hu hm
        cases hu with
        | nil =>
          exact (ih j (Nat.lt_succ_self j) required bound).1 skip [] (.nil j) hm
        | @cons _ i k earlier lo ordered within prev =>
          by_cases hkj : k = j
          · subst k
            let v : Fin (j + 1) := ⟨i, ordered.trans_lt (Nat.lt_succ_self j)⟩
            have hc := put v (Finset.mem_univ v)
            change (if d.first j ≤ i then
              solve d (d.past i) (required && !d.touches i j) + (d.weight i j : Score) else ⊥)
                ≤ bound at hc
            simp only [lo, ↓reduceIte, add_int_le_iff] at hc
            have hb := (ih (d.past i) ((d.past_le i).trans_lt v.isLt)
              (required && !d.touches i j) _).1 hc earlier prev
                ((meets_cons d required i j earlier).1 hm)
            simpa only [unionScore, WithBot.coe_add] using (add_int_le_iff _ _ _).2 hb
          · have hk : k < j := by omega
            exact (ih j (Nat.lt_succ_self j) required bound).1 skip _
              (.cons lo ordered hk prev) hm
      · intro hu
        refine ⟨?_, ?_⟩
        · apply (ih j (Nat.lt_succ_self j) required bound).2
          intro u legal meet
          exact hu u (legal.mono (Nat.le_succ j)) meet
        · intro i _
          unfold candidate
          split_ifs with lo
          · rw [add_int_le_iff]
            apply (ih (d.past i.val) ((d.past_le i.val).trans_lt i.isLt)
              (required && !d.touches i.val j) _).2
            intro u legal meet
            apply (add_int_le_iff _ _ _).1
            have hi : i.val ≤ j := by omega
            simpa only [unionScore, WithBot.coe_add] using
              hu ((i.val, j) :: u) (.cons lo hi (Nat.lt_succ_self j) legal)
                ((meets_cons d required i.val j u).2 meet)
          · exact bot_le

theorem every_legal_score_le (d : Input) (n : ℕ) (required : Bool)
    (u : List Component) (legal : Legal d n u) (meet : meets d required u) :
    (unionScore d u : Score) ≤ solve d n required :=
  (solve_le_iff d n required _).1 le_rfl u legal meet

theorem solve_attains (d : Input) (n : ℕ) (required : Bool) (z : ℤ)
    (hz : solve d n required = (z : Score)) :
    ∃ u, Legal d n u ∧ meets d required u ∧ unionScore d u = z := by
  classical
  by_contra missing
  have hUpper : Upper d n required ((z - 1 : ℤ) : Score) := by
    intro u legal meet
    have bound := every_legal_score_le d n required u legal meet
    rw [hz] at bound
    have hle := WithBot.coe_le_coe.mp bound
    have hne : unionScore d u ≠ z := fun eq => missing ⟨u, legal, meet, eq⟩
    exact WithBot.coe_le_coe.mpr (by omega)
  have bound := (solve_le_iff d n required ((z - 1 : ℤ) : Score)).2 hUpper
  rw [hz] at bound
  have hle := WithBot.coe_le_coe.mp bound
  omega

theorem solve_succ_eq (d : Input) (j : ℕ) (required : Bool) :
    solve d (j + 1) required =
      max (solve d j required)
        ((Finset.Icc (d.first j) j).sup fun i =>
          solve d (d.past i) (required && !d.touches i j) + (d.weight i j : Score)) := by
  rw [solve, step]
  congr 1
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro i _
    have hi : i.val ≤ j := Nat.le_of_lt_succ i.isLt
    unfold candidate
    split_ifs with lo
    · exact Finset.le_sup (f := fun k : ℕ =>
          solve d (d.past k) (required && !d.touches k j) + (d.weight k j : Score))
        (Finset.mem_Icc.mpr ⟨lo, hi⟩)
    · exact bot_le
  · rw [Finset.sup_le_iff]
    intro i hi
    obtain ⟨lo, top⟩ := Finset.mem_Icc.mp hi
    let k : Fin (j + 1) := ⟨i, Nat.lt_succ_of_le top⟩
    have bound := Finset.le_sup
      (f := candidate d j (fun a _ => solve d a) required) (Finset.mem_univ k)
    simpa [candidate, k, lo] using bound

end FVLT.IntervalUnion
