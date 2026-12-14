import FVLT.OrdinalGraph

/-! Free-variable infrastructure and the ordinal-code input bridge for
arithmetic formulas. -/
namespace FVLT.PrimeBoundary.Hierarchy.Constructible

open FVLT.PrimeBoundary.Hierarchy.Arith
open Formula

set_option linter.style.haveILetI false

/-- The free variables of an arithmetic formula. -/
def freeVars : Formula → Finset ℕ
  | numeral i _ => {i}
  | equal i j => {i,j}
  | plus i j k => {i,j,k}
  | times i j k => {i,j,k}
  | neg a => freeVars a
  | disj a b => freeVars a ∪ freeVars b
  | someNat i a => (freeVars a).erase i

lemma holds_eq_of_freeVars {a : Formula} {v w : ℕ → ℕ}
    (h : ∀ i ∈ freeVars a, v i = w i) : holds a v ↔ holds a w := by
  induction a generalizing v w with
  | numeral i n =>
      have hi : v i = w i := h i (by simp [freeVars])
      simp [holds, hi]
  | equal i j =>
      have hi : v i = w i := h i (by simp [freeVars])
      have hj : v j = w j := h j (by simp [freeVars])
      simp [holds, hi, hj]
  | plus i j k =>
      have hi : v i = w i := h i (by simp [freeVars])
      have hj : v j = w j := h j (by simp [freeVars])
      have hk : v k = w k := h k (by simp [freeVars])
      simp [holds, hi, hj, hk]
  | times i j k =>
      have hi : v i = w i := h i (by simp [freeVars])
      have hj : v j = w j := h j (by simp [freeVars])
      have hk : v k = w k := h k (by simp [freeVars])
      simp [holds, hi, hj, hk]
  | neg a ih => exact not_congr (ih h)
  | disj a b iha ihb =>
      exact or_congr
        (iha (fun i hi => h i (by simp [freeVars, hi])))
        (ihb (fun i hi => h i (by simp [freeVars, hi])))
  | someNat i a ih =>
      have hup : ∀ n j, j ∈ freeVars a →
          (Function.update v i n) j = (Function.update w i n) j := by
        intro n j hj
        by_cases hji : j = i
        · subst j; simp
        · have hj' : j ∈ freeVars (someNat i a) := by
            simp [freeVars, Finset.mem_erase, hji, hj]
          have e := h j hj'
          simpa [Function.update, hji] using e
      simp only [holds]
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨n, (ih (hup n)).mp hn⟩
      · rintro ⟨n, hn⟩
        exact ⟨n, (ih (hup n)).mpr hn⟩

/-- Bind a list of variables to the value of `z`. -/
def bindVars (z : ℕ) : List ℕ → Formula → Formula
  | [], f => f
  | i :: is, f =>
      someNat i (conjunction (equal i z) (bindVars z is f))

/-- The valuation produced by `bindVars`. -/
def bindVals (z : ℕ) : List ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | [], v => v
  | i :: is, v => bindVals z is (Function.update v i (v z))

lemma holds_bindVars (z : ℕ) (l : List ℕ) (f : Formula) (v : ℕ → ℕ)
    (hz : z ∉ l) :
    holds (bindVars z l f) v ↔ holds f (bindVals z l v) := by
  induction l generalizing v with
  | nil => rfl
  | cons i is ih =>
      have hzi : z ≠ i := by
        intro e
        subst i
        exact hz (by simp)
      have hzis : z ∉ is := by
        intro hm
        exact hz (by simp [hm])
      simp only [bindVars, holds, holds_conjunction, bindVals]
      constructor
      · rintro ⟨n, hn, hnb⟩
        have hnz : n = v z := by
          simpa [Function.update, hzi] using hn
        subst n
        exact (ih (Function.update v i (v z)) hzis).mp hnb
      · intro h
        have hnb := (ih (Function.update v i (v z)) hzis).mpr h
        exact ⟨v z, by simp [Function.update, hzi], hnb⟩

lemma bindVals_not_mem (z : ℕ) (l : List ℕ) (v : ℕ → ℕ) {i : ℕ}
    (hi : i ∉ l) : bindVals z l v i = v i := by
  induction l generalizing v with
  | nil => rfl
  | cons j js ih =>
      have hij : i ≠ j := by
        intro e
        subst j
        exact hi (by simp)
      have his : i ∉ js := by
        intro hm
        exact hi (by simp [hm])
      simp [bindVals, ih _ his, Function.update, hij]

lemma bindVals_mem (z : ℕ) (l : List ℕ) (v : ℕ → ℕ)
    (hl : l.Nodup) (hz : z ∉ l) {i : ℕ} (hi : i ∈ l) :
    bindVals z l v i = v z := by
  induction l generalizing v with
  | nil => simp at hi
  | cons j js ih =>
      rw [List.nodup_cons] at hl
      have hzjs : z ∉ js := by
        intro hm
        exact hz (by simp [hm])
      have hzj : z ≠ j := by
        intro e
        subst j
        exact hz (by simp)
      simp only [List.mem_cons] at hi
      rcases hi with rfl | his
      · simp only [bindVals]
        rw [bindVals_not_mem z js _ hl.1]
        simp [Function.update]
      · simp only [bindVals]
        rw [ih _ hl.2 hzjs his]
        simp [Function.update, hzj]

/-- A variable larger than every member of a finite set. -/
def freshVar (s : Finset ℕ) : ℕ := s.sup id + 1

lemma lt_freshVar {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) : i < freshVar s := by
  exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)

lemma freshVar_pos (s : Finset ℕ) : 0 < freshVar s := by
  simp [freshVar]

lemma freshVar_not_mem (s : Finset ℕ) : freshVar s ∉ s := by
  intro h
  exact (Nat.lt_irrefl _ (lt_freshVar h))

/-- Replace the constant diagonal input `v 0` by its ordinal code. -/
noncomputable def codeInput (a : Formula) : Formula :=
  someNat (freshVar (freeVars a))
    (conjunction (ordGraphAt 0 (freshVar (freeVars a)))
      (bindVars (freshVar (freeVars a)) (freeVars a).toList a))

lemma holds_codeInput (a : Formula) (v : ℕ → ℕ) :
    holds (codeInput a) v ↔ holds a (fun _ => ordinalCode (v 0)) := by
  let z := freshVar (freeVars a)
  let l := (freeVars a).toList
  have hz : z ∉ l := by
    simpa [l, z] using freshVar_not_mem (freeVars a)
  have hnodup : l.Nodup := by
    simpa [l] using Finset.nodup_toList (freeVars a)
  have hz0 : z ≠ 0 := by
    have hp : 0 < z := by simpa [z] using freshVar_pos (freeVars a)
    omega
  simp only [codeInput, holds, holds_conjunction]
  change (∃ n, holds (ordGraphAt 0 z) (Function.update v z n) ∧
      holds (bindVars z l a) (Function.update v z n)) ↔ _
  constructor
  · rintro ⟨n, hno, hnb⟩
    have hnv : n = ordinalCode (v 0) := by
      have h' := (ordGraphAt_iff 0 z (Function.update v z n)).mp hno
      simpa [Function.update, Ne.symm hz0] using h'
    subst n
    have hb := (holds_bindVars z l a
      (Function.update v z (ordinalCode (v 0))) hz).mp hnb
    apply (holds_eq_of_freeVars (a := a)
      (v := bindVals z l (Function.update v z (ordinalCode (v 0))))
      (w := fun _ => ordinalCode (v 0)) ?_).mp hb
    intro i hi
    have hil : i ∈ l := by simpa [l] using hi
    rw [bindVals_mem z l _ hnodup hz hil]
    simp [Function.update]
  · intro h
    refine ⟨ordinalCode (v 0), ?_, ?_⟩
    · apply (ordGraphAt_iff 0 z _).mpr
      simp [Function.update, Ne.symm hz0]
    · apply (holds_bindVars z l a _ hz).mpr
      apply (holds_eq_of_freeVars (a := a)
        (v := fun _ => ordinalCode (v 0))
        (w := bindVals z l (Function.update v z (ordinalCode (v 0)))) ?_).mp h
      intro i hi
      have hil : i ∈ l := by simpa [l] using hi
      rw [bindVals_mem z l _ hnodup hz hil]
      simp [Function.update]

end FVLT.PrimeBoundary.Hierarchy.Constructible