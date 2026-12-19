import RouteWitness

/- Adaptive route queries at 720720, Lean 4.36.0. -/
namespace RouteClockAdaptive
open RouteWitness
abbrev Route := List Nat
abbrev Query := Fin 11

def questions : List Query := [2,3,4,5,6,7,8,9]
def Identified (C : List Route) : Prop := ∀ a ∈ C, ∀ b ∈ C, a = b
def identifiedB (C : List Route) : Bool := C.all (fun a => C.all (fun b => a == b))
def cell (C : List Route) (i : Query) (r : Route) : List Route :=
  C.filter (fun s => readAt s i == readAt r i)

/-- Existence of an exact deterministic decision tree of height at most k.
    The query branches are indexed by representative routes; `cell` depends only
    on the observed value. Empty cells need not be queried. -/
inductive Can : Nat → List Route → Prop where
  | done {k C} : Identified C → Can k C
  | ask {k C} (i : Query) : i ∈ questions →
      (∀ r ∈ C, Can k (cell C i r)) → Can (k+1) C

/-- Bounded Bellman recursion; constant questions are harmless (fuel decreases). -/
def can : Nat → List Route → Bool
  | 0, C => identifiedB C
  | k+1, C => identifiedB C ||
      questions.any (fun i => C.all (fun r => can k (cell C i r)))

theorem identified_iff (C : List Route) : identifiedB C = true ↔ Identified C := by
  simp [identifiedB, Identified, List.all_eq_true]

theorem can_iff (k : Nat) (C : List Route) : can k C = true ↔ Can k C := by
  induction k generalizing C with
  | zero =>
    constructor
    · intro h
      exact Can.done ((identified_iff C).mp h)
    · intro h
      cases h with
      | done h => exact (identified_iff C).mpr h
  | succ k ih =>
    constructor
    · intro h
      simp only [can, Bool.or_eq_true, List.any_eq_true, List.all_eq_true] at h
      rcases h with h | ⟨i, hi, h⟩
      · exact Can.done ((identified_iff C).mp h)
      · exact Can.ask i hi (fun r hr => (ih (cell C i r)).mp (h r hr))
    · intro h
      simp only [can, Bool.or_eq_true, List.any_eq_true, List.all_eq_true]
      cases h with
      | done h => exact Or.inl ((identified_iff C).mpr h)
      | ask i hi h =>
        exact Or.inr ⟨i, hi, fun r hr => (ih (cell C i r)).mpr (h r hr)⟩

/-- Restricting a candidate set cannot make it harder. -/
theorem can_mono {k : Nat} {C : List Route} (h : Can k C)
    {D : List Route} (sub : ∀ r ∈ D, r ∈ C) : Can k D := by
  induction h generalizing D with
  | done h =>
    exact Can.done (fun a ha b hb => h a (sub a ha) b (sub b hb))
  | ask i hi h ih =>
    apply Can.ask i hi
    intro r hr
    apply ih r (sub r hr)
    intro s hs
    simp only [cell, List.mem_filter] at hs ⊢
    exact ⟨sub s hs.1, hs.2⟩

/-- A query returning the same reading has exactly the same continuation cell. -/
theorem cell_eq_of_reading_eq (C : List Route) (i : Query) (r s : Route)
    (h : readAt r i = readAt s i) : cell C i r = cell C i s := by
  simp [cell,h]

def signature (J : List Query) (r : Route) : List Nat := J.map (readAt r)
def Separates (J : List Query) (C : List Route) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, signature J a = signature J b → a = b

def separatesB (J : List Query) (C : List Route) : Bool :=
  C.all (fun a => C.all (fun b => !(signature J a == signature J b) || (a == b)))

theorem separates_iff (J : List Query) (C : List Route) :
    separatesB J C = true ↔ Separates J C := by
  simp only [separatesB, Separates, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true, beq_iff_eq]
  constructor
  · intro h a ha b hb he
    rcases h a ha b hb with hn | hab
    · simp [he] at hn
    · exact hab
  · intro h a ha b hb
    by_cases he : signature J a = signature J b
    · exact Or.inr (h a ha b hb he)
    · exact Or.inl (by simpa using he)

/-- All subsequences of the fixed checkpoint alphabet, including the empty list. -/
def schedules : List Query → List (List Query)
  | [] => [[]]
  | i::is => let tail := schedules is; tail ++ tail.map (List.cons i)

def fixedCan (k : Nat) (C : List Route) : Bool :=
  (schedules questions).any (fun J => decide (J.length ≤ k) && separatesB J C)

/-- Query a separating schedule in order; no adaptivity is needed. -/
theorem schedule_can (J : List Query) (C : List Route)
    (legal : ∀ i ∈ J, i ∈ questions) (sep : Separates J C) : Can J.length C := by
  induction J generalizing C with
  | nil =>
    exact Can.done (fun a ha b hb => sep a ha b hb rfl)
  | cons i J ih =>
    change Can (J.length+1) C
    apply Can.ask i (legal i (by simp))
    intro r hr
    apply ih (cell C i r) (fun j hj => legal j (by simp [hj]))
    intro a ha b hb e
    simp only [cell,List.mem_filter,beq_iff_eq] at ha hb
    apply sep a ha.1 b hb.1
    change readAt a i :: signature J a = readAt b i :: signature J b
    rw [ha.2,hb.2,e]

/-- A larger worst-case budget never hurts. -/
theorem can_succ {k : Nat} {C : List Route} (h : Can k C) : Can (k+1) C := by
  induction h with
  | done h => exact Can.done h
  | ask i hi h ih => exact Can.ask i hi ih

theorem can_of_le {k l : Nat} {C : List Route} (h : k ≤ l) (hc : Can k C) : Can l C := by
  induction h with
  | refl => exact hc
  | step h ih => exact can_succ ih

theorem schedules_legal (Qs J : List Query) (h : J ∈ schedules Qs) :
    ∀ i ∈ J, i ∈ Qs := by
  induction Qs generalizing J with
  | nil =>
    simp [schedules] at h
    subst J
    simp
  | cons q qs ih =>
    simp only [schedules,List.mem_append,List.mem_map] at h
    rcases h with h | ⟨K,hK,rfl⟩
    · intro i hi
      exact List.mem_cons_of_mem q (ih J h i hi)
    · intro i hi
      simp only [List.mem_cons] at hi ⊢
      exact hi.elim Or.inl (fun hj => Or.inr (ih K hK i hj))

theorem fixedCan_iff (k : Nat) (C : List Route) :
    fixedCan k C = true ↔ ∃ J ∈ schedules questions, J.length ≤ k ∧ Separates J C := by
  simp [fixedCan,List.any_eq_true,Bool.and_eq_true,separates_iff]

theorem adaptive_of_fixed (k : Nat) (C : List Route) (h : fixedCan k C = true) : Can k C := by
  obtain ⟨J,hJ,hk,hs⟩ := (fixedCan_iff k C).mp h
  exact can_of_le hk (schedule_can J C (schedules_legal questions J hJ) hs)

end RouteClockAdaptive
