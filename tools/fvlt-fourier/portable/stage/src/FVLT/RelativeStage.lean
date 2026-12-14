import FVLT.StageSemantics
import FVLT.TransferAPI

/-! Oracle-relative form of the `S_{ω+1}` stage.  The oracle is a real
`A : Set ℕ`; arithmetic oracle formulas and membership oracle formulas are
translated into one another.  This is the relativization needed before any
honest iteration beyond the arithmetic stage. -/
namespace FVLT.PrimeBoundary.Hierarchy.Constructible

open Set
open FVLT.PrimeBoundary.Hierarchy.Arith
open FVLT.PrimeBoundary.Hierarchy.Constructible.Discipline
open Formula
open SetFormula
open scoped Classical

set_option linter.style.haveILetI false

/-- Arithmetic formulas with an additional unary predicate on natural numbers. -/
inductive OFormula
  | base (a : Formula)
  | oracle (i : ℕ)
  | neg (a : OFormula)
  | disj (a b : OFormula)
  | someNat (i : ℕ) (a : OFormula)

/-- Membership formulas with an oracle predicate on HF codes. -/
inductive OSetFormula
  | base (φ : SetFormula)
  | oracle (t : HTerm)
  | neg (a : OSetFormula)
  | disj (a b : OSetFormula)
  | some (i : ℕ) (a : OSetFormula)

/-- Conjunction in the oracle arithmetic language. -/
def oconj (a b : OFormula) : OFormula :=
  OFormula.neg (OFormula.disj (OFormula.neg a) (OFormula.neg b))

/-- Conjunction in the oracle membership language. -/
def sconj (a b : OSetFormula) : OSetFormula :=
  OSetFormula.neg (OSetFormula.disj (OSetFormula.neg a) (OSetFormula.neg b))

/-- Satisfaction for oracle arithmetic formulas. -/
def holdsO (A : Set ℕ) : OFormula → (ℕ → ℕ) → Prop
  | .base a, v => holds a v
  | .oracle i, v => v i ∈ A
  | .neg a, v => ¬ holdsO A a v
  | .disj a b, v => holdsO A a v ∨ holdsO A b v
  | .someNat i a, v => ∃ n, holdsO A a (Function.update v i n)

/-- Satisfaction for oracle membership formulas.  The oracle is the copy of
`A` inside the ordinal-coded natural numbers. -/
def satO (A : Set ℕ) (ρ : ℕ → ℕ) : OSetFormula → Prop
  | .base φ => sat ρ φ
  | .oracle t => evalTerm ρ t ∈ ordinalCode '' A
  | .neg a => ¬ satO A ρ a
  | .disj a b => satO A ρ a ∨ satO A ρ b
  | .some i a => ∃ x, satO A (Function.update ρ i x) a

lemma holdsO_oconj (A : Set ℕ) (a b : OFormula) (v : ℕ → ℕ) :
    holdsO A (oconj a b) v ↔ holdsO A a v ∧ holdsO A b v := by
  simp [oconj, holdsO]

lemma satO_sconj (A : Set ℕ) (ρ : ℕ → ℕ) (a b : OSetFormula) :
    satO A ρ (sconj a b) ↔ satO A ρ a ∧ satO A ρ b := by
  simp [sconj, satO]

/-- Bind one oracle-arithmetic variable to a fixed natural parameter. -/
def bindConstO (i c : ℕ) (a : OFormula) : OFormula :=
  OFormula.someNat i (oconj (OFormula.base (Formula.numeral i c)) a)

lemma holdsO_bindConstO (A : Set ℕ) (i c : ℕ) (a : OFormula) (ρ : ℕ → ℕ) :
    holdsO A (bindConstO i c a) ρ ↔ holdsO A a (Function.update ρ i c) := by
  simp [bindConstO, holdsO, holdsO_oconj, holds]

/-- Translate arithmetic formulas with an oracle into membership formulas
with the corresponding oracle on ordinal codes. -/
noncomputable def transArithO : OFormula → OSetFormula
  | .base a => OSetFormula.base (transArith a)
  | .oracle i => OSetFormula.oracle (.var i)
  | .neg a => OSetFormula.neg (transArithO a)
  | .disj a b => OSetFormula.disj (transArithO a) (transArithO b)
  | .someNat i a =>
      OSetFormula.some i (sconj (OSetFormula.base (ordF i)) (transArithO a))

/-- All variable indices occurring in an oracle membership formula. -/
def allVarsO : OSetFormula → Finset ℕ
  | .base φ => allVars φ
  | .oracle t => termVars t
  | .neg a => allVarsO a
  | .disj a b => allVarsO a ∪ allVarsO b
  | .some i a => insert i (allVarsO a)

/-- Free variables of an oracle arithmetic formula. -/
def freeVarsO : OFormula → Finset ℕ
  | .base a => freeVars a
  | .oracle i => {i}
  | .neg a => freeVarsO a
  | .disj a b => freeVarsO a ∪ freeVarsO b
  | .someNat i a => (freeVarsO a).erase i

lemma holdsO_eq_of_freeVars {A : Set ℕ} {a : OFormula} {v w : ℕ → ℕ}
    (h : ∀ i ∈ freeVarsO a, v i = w i) : holdsO A a v ↔ holdsO A a w := by
  induction a generalizing v w with
  | base a =>
      apply holds_eq_of_freeVars
      intro i hi
      exact h i (by simpa [freeVarsO] using hi)
  | oracle i =>
      have hi : v i = w i := h i (by simp [freeVarsO])
      simp [holdsO, hi]
  | neg a ih =>
      exact not_congr (ih h)
  | disj a b iha ihb =>
      exact or_congr
        (iha (fun i hi => h i (by simp [freeVarsO, hi])))
        (ihb (fun i hi => h i (by simp [freeVarsO, hi])))
  | someNat i a ih =>
      have hup : ∀ n j, j ∈ freeVarsO a →
          (Function.update v i n) j = (Function.update w i n) j := by
        intro n j hj
        by_cases hji : j = i
        · subst j; simp
        · have hj' : j ∈ freeVarsO (OFormula.someNat i a) := by
            simp [freeVarsO, Finset.mem_erase, hji, hj]
          have e := h j hj'
          simpa [Function.update, hji] using e
      simp only [holdsO]
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨n, (ih (hup n)).mp hn⟩
      · rintro ⟨n, hn⟩
        exact ⟨n, (ih (hup n)).mpr hn⟩

/-- Bind a list of oracle-arithmetic variables to the value of `z`. -/
def bindVarsO (z : ℕ) : List ℕ → OFormula → OFormula
  | [], f => f
  | i :: is, f =>
      OFormula.someNat i (oconj (OFormula.base (Formula.equal i z))
        (bindVarsO z is f))

lemma holdsO_bindVarsO (A : Set ℕ) (z : ℕ) (l : List ℕ) (f : OFormula)
    (v : ℕ → ℕ) (hz : z ∉ l) :
    holdsO A (bindVarsO z l f) v ↔ holdsO A f (bindVals z l v) := by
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
      simp only [bindVarsO, holdsO, holdsO_oconj, holds, bindVals]
      constructor
      · rintro ⟨n, hn, hnb⟩
        have hnz : n = v z := by
          simpa [Function.update, hzi] using hn
        subst n
        exact (ih (Function.update v i (v z)) hzis).mp hnb
      · intro h
        have hnb := (ih (Function.update v i (v z)) hzis).mpr h
        exact ⟨v z, by simp [Function.update, hzi], hnb⟩

/-- The arithmetic oracle formula saying that an HF term's value lies in the
ordinal-coded copy of `A`. -/
noncomputable def oracleAtF (k l : ℕ) : HTerm → OFormula
  | .var i =>
      OFormula.someNat k (oconj (OFormula.base (ordGraphAt k i))
        (OFormula.oracle k))
  | .const x =>
      bindConstO l x (OFormula.someNat k
        (oconj (OFormula.base (ordGraphAt k l)) (OFormula.oracle k)))

lemma holds_oracleAtF (A : Set ℕ) (k l : ℕ) (t : HTerm) (ρ : ℕ → ℕ)
    (hk : k ∉ termVars t) (hl : l ∉ termVars t) (hkl : k ≠ l) :
    holdsO A (oracleAtF k l t) ρ ↔ evalTerm ρ t ∈ ordinalCode '' A := by
  cases t with
  | var i =>
      have hki : k ≠ i := by
        intro e
        subst i
        exact hk (by simp [termVars])
      simp only [oracleAtF, holdsO, holdsO_oconj,
        evalTerm, Set.mem_image]
      constructor
      · rintro ⟨n, hno, hnA⟩
        have hnc : ρ i = ordinalCode n := by
          have h' := (ordGraphAt_iff k i (Function.update ρ k n)).mp hno
          simpa [Function.update, hki, Ne.symm hki] using h'
        exact ⟨n, by simpa using hnA, hnc.symm⟩
      · rintro ⟨n, hnA, hnc⟩
        refine ⟨n, ?_, by simpa using hnA⟩
        apply (ordGraphAt_iff k i _).mpr
        simpa [Function.update, hki, Ne.symm hki] using hnc.symm
  | const x =>
      simp only [oracleAtF, holdsO_bindConstO, holdsO, holdsO_oconj,
        evalTerm, Set.mem_image]
      constructor
      · rintro ⟨n, hno, hnA⟩
        have hnc : x = ordinalCode n := by
          have h' := (ordGraphAt_iff k l
            (Function.update (Function.update ρ l x) k n)).mp hno
          simpa [Function.update, hkl, Ne.symm hkl] using h'
        exact ⟨n, by simpa using hnA, hnc.symm⟩
      · rintro ⟨n, hnA, hnc⟩
        refine ⟨n, ?_, by simpa using hnA⟩
        apply (ordGraphAt_iff k l _).mpr
        simpa [Function.update, hkl, Ne.symm hkl] using hnc.symm

/-- Translate oracle membership formulas to oracle arithmetic formulas. -/
noncomputable def transSetOAt (k l : ℕ) : OSetFormula → OFormula
  | .base φ => OFormula.base (transSet φ)
  | .oracle t => oracleAtF k l t
  | .neg a => OFormula.neg (transSetOAt k l a)
  | .disj a b => OFormula.disj (transSetOAt k l a) (transSetOAt k l b)
  | .some i a => OFormula.someNat i (transSetOAt k l a)

lemma holds_transSetOAt (A : Set ℕ) (k l : ℕ) (a : OSetFormula) :
    ∀ ρ, k ∉ allVarsO a → l ∉ allVarsO a → k ≠ l →
      (holdsO A (transSetOAt k l a) ρ ↔ satO A ρ a) := by
  induction a with
  | base φ =>
      intro ρ hk hl hkl
      exact holds_transSet φ ρ
  | oracle t =>
      intro ρ hk hl hkl
      exact holds_oracleAtF A k l t ρ hk hl hkl
  | neg a ih =>
      intro ρ hk hl hkl
      simp only [transSetOAt, holdsO, satO]
      exact not_congr (ih ρ hk hl hkl)
  | disj a b iha ihb =>
      intro ρ hk hl hkl
      have hka : k ∉ allVarsO a := by
        intro h; exact hk (by simp [allVarsO, h])
      have hla : l ∉ allVarsO a := by
        intro h; exact hl (by simp [allVarsO, h])
      have hkb : k ∉ allVarsO b := by
        intro h; exact hk (by simp [allVarsO, h])
      have hlb : l ∉ allVarsO b := by
        intro h; exact hl (by simp [allVarsO, h])
      simp only [transSetOAt, holdsO, satO]
      exact or_congr (iha ρ hka hla hkl) (ihb ρ hkb hlb hkl)
  | some i a ih =>
      intro ρ hk hl hkl
      have hka : k ∉ allVarsO a := by
        intro h; exact hk (by simp [allVarsO, h])
      have hla : l ∉ allVarsO a := by
        intro h; exact hl (by simp [allVarsO, h])
      simp only [transSetOAt, holdsO, satO]
      exact exists_congr fun n => ih (Function.update ρ i n) hka hla hkl

/-- Closed translation of an oracle membership formula. -/
noncomputable def transSetO (a : OSetFormula) : OFormula :=
  let k := freshVar (allVarsO a)
  let l := freshVar (insert k (allVarsO a))
  transSetOAt k l a

lemma holds_transSetO (A : Set ℕ) (a : OSetFormula) (ρ : ℕ → ℕ) :
    holdsO A (transSetO a) ρ ↔ satO A ρ a := by
  let k := freshVar (allVarsO a)
  let l := freshVar (insert k (allVarsO a))
  have hk : k ∉ allVarsO a := freshVar_not_mem _
  have hklmem : k ∈ insert k (allVarsO a) := Finset.mem_insert_self _ _
  have hkl : k ≠ l := by
    have hlt : k < l := lt_freshVar hklmem
    omega
  have hl : l ∉ allVarsO a := by
    intro h
    have hlt : l < l := lt_freshVar (Finset.mem_insert_of_mem h)
    exact (Nat.lt_irrefl _ hlt)
  exact holds_transSetOAt A k l a ρ hk hl hkl

lemma guard_satO (A : Set ℕ) (v : ℕ → ℕ) (i : ℕ) (p : OSetFormula) :
    satO A (coded v) (OSetFormula.some i
      (sconj (OSetFormula.base (ordF i)) p)) ↔
      ∃ n, satO A (coded (Function.update v i n)) p := by
  simp only [satO, satO_sconj, sOrd, Function.update_self]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, h⟩
    exact ⟨n, by rwa [← coded_update]⟩
  · rintro ⟨n, h⟩
    exact ⟨c n, ⟨n, rfl⟩, by rwa [coded_update]⟩

lemma holds_transArithO (A : Set ℕ) (a : OFormula) (v : ℕ → ℕ) :
    holdsO A a v ↔ satO A (coded v) (transArithO a) := by
  induction a generalizing v with
  | base a =>
      simpa only [holdsO, satO, transArithO] using holds_transArith a v
  | oracle i =>
      simp only [holdsO, satO, transArithO, evalTerm, coded, Set.mem_image]
      constructor
      · intro h
        exact ⟨v i, h, rfl⟩
      · rintro ⟨n, hnA, hnc⟩
        have hni : n = v i := ordinalCode_injective hnc
        simpa [hni] using hnA
  | neg a ih =>
      simp only [holdsO, transArithO, satO]
      exact not_congr (ih v)
  | disj a b iha ihb =>
      simp only [holdsO, transArithO, satO]
      exact or_congr (iha v) (ihb v)
  | someNat i a ih =>
      simp only [holdsO, transArithO]
      rw [guard_satO]
      exact exists_congr fun n => ih (Function.update v i n)

/-- Oracle version of diagonal input coding. -/
noncomputable def codeInputO (a : OFormula) : OFormula :=
  let z := freshVar (freeVarsO a)
  OFormula.someNat z (oconj (OFormula.base (ordGraphAt 0 z))
    (bindVarsO z (freeVarsO a).toList a))

lemma holds_codeInputO (A : Set ℕ) (a : OFormula) (v : ℕ → ℕ) :
    holdsO A (codeInputO a) v ↔
      holdsO A a (fun _ => ordinalCode (v 0)) := by
  let z := freshVar (freeVarsO a)
  let l := (freeVarsO a).toList
  have hz : z ∉ l := by
    simpa [l, z] using freshVar_not_mem (freeVarsO a)
  have hnodup : l.Nodup := by
    simpa [l] using Finset.nodup_toList (freeVarsO a)
  have hz0 : z ≠ 0 := by
    have hp : 0 < z := by simpa [z] using freshVar_pos (freeVarsO a)
    omega
  simp only [codeInputO, holdsO, holdsO_oconj]
  change (∃ n, holds (ordGraphAt 0 z) (Function.update v z n) ∧
      holdsO A (bindVarsO z l a) (Function.update v z n)) ↔ _
  constructor
  · rintro ⟨n, hno, hnb⟩
    have hnv : n = ordinalCode (v 0) := by
      have h' := (ordGraphAt_iff 0 z (Function.update v z n)).mp hno
      simpa [Function.update, Ne.symm hz0] using h'
    subst n
    have hb := (holdsO_bindVarsO A z l a
      (Function.update v z (ordinalCode (v 0))) hz).mp hnb
    apply (holdsO_eq_of_freeVars (a := a)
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
    · apply (holdsO_bindVarsO A z l a _ hz).mpr
      apply (holdsO_eq_of_freeVars (a := a)
        (v := fun _ => ordinalCode (v 0))
        (w := bindVals z l (Function.update v z (ordinalCode (v 0)))) ?_).mp h
      intro i hi
      have hil : i ∈ l := by simpa [l] using hi
      rw [bindVals_mem z l _ hnodup hz hil]
      simp [Function.update]

/-- Arithmetic sets relative to a real oracle. -/
def relativeArithmeticSets (A : Set ℕ) : Set (Set ℕ) :=
  {B | ∃ a : OFormula, ∀ n, n ∈ B ↔ holdsO A a (fun _ => n)}

/-- The oracle-relative real section: membership definitions over HF with an
oracle predicate on the ordinal-coded natural numbers. -/
def relativeRealSection (A : Set ℕ) : Set (Set ℕ) :=
  {B | ∃ φ : OSetFormula, ∀ n, n ∈ B ↔
    satO A (fun _ => ordinalCode n) φ}

lemma relativeRealSection_subset_arithmetic (A : Set ℕ) {B : Set ℕ}
    (hB : B ∈ relativeRealSection A) : B ∈ relativeArithmeticSets A := by
  rcases hB with ⟨φ, hφ⟩
  refine ⟨codeInputO (transSetO φ), fun n => ?_⟩
  rw [hφ n, ← holds_transSetO A φ]
  exact (holds_codeInputO A (transSetO φ) (fun _ => n)).symm

lemma arithmetic_subset_relativeRealSection (A : Set ℕ) {B : Set ℕ}
    (hB : B ∈ relativeArithmeticSets A) : B ∈ relativeRealSection A := by
  rcases hB with ⟨a, ha⟩
  refine ⟨transArithO a, fun n => ?_⟩
  rw [ha n]
  have h := holds_transArithO A a (fun _ => n)
  exact h

/-- The oracle-relative `S_{ω+1}` milestone. -/
theorem relative_Sω1_eq_H (A : Set ℕ) :
    relativeRealSection A = relativeArithmeticSets A := by
  apply Set.Subset.antisymm
  · intro B hB
    exact relativeRealSection_subset_arithmetic A hB
  · intro B hB
    exact arithmetic_subset_relativeRealSection A hB

end FVLT.PrimeBoundary.Hierarchy.Constructible