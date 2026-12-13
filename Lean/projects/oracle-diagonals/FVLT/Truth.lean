import FVLT.Jump
/-! General truth-level criteria. Formula meanings are sets of natural indices. -/
namespace FVLT.Oracle
open Nat
open scoped Classical
noncomputable section
def Defined (s : SyntaxData) (A : RealSet) := ∃ a, ∀ n, n ∈ A ↔ s.sat a n
def Stable (s : SyntaxData) := ∀ (A : RealSet) (a b : ℕ),
  (∀ n > b, n ∈ A ↔ s.sat a n) → Defined s A
variable (s : SyntaxData) {X A B : RealSet}

theorem not_defined (m : A ∈ family s X) : ¬Defined s A := by
  rintro ⟨a,ha⟩
  exact omission s m a (Set.ext ha)

theorem truth_test (stable : Stable s) (ht : Red s.truth X) :
    A ∈ family s X ↔ Red A X ∧ ¬Defined s A := by
  constructor
  · intro h
    exact ⟨reduce_many (relative_many s h).1 (C.query _) ht,not_defined s h⟩
  rintro ⟨ha,hn⟩
  rw [exact_test]
  constructor
  · have dq := (s.groundC X).comp (((C.input.mem ha).ite (.const s.no) (.const s.yes)).pair C.input)
    refine ⟨_,dq,fun n => ?_⟩
    by_cases h : n ∈ A <;> simp [h,s.groundOK,s.noOK,s.yesOK]
  · let P := fun z n => R z < n ∧ disagree s A (L z) n
    have tot (z) : ∃ n, P z n := by
      by_contra bad
      apply hn
      apply stable A (L z) (R z)
      intro n lt
      have h : ¬disagree s A (L z) n := fun e => bad ⟨n,lt,e⟩
      unfold disagree at h
      tauto
    have test : D X (fun z => P (L z) (R z)) := by
      have d := ((s.groundC X).comp ((C.left.comp C.left).pair C.right)).mem ht
      have m := C.right.mem ha
      apply ((C.right.comp C.left).lt C.right).and
      apply ((m.and d).or (m.not.and d.not)).congr
      intro n
      simp only [disagree,s.groundOK]
      tauto
    obtain ⟨w,cw,hw⟩ := search test tot
    exact ⟨w,cw,fun a b => by simpa [P,L,R] using (hw (pair a b)).1⟩

/-- A class of oracles closed under reductions and join, containing truth. -/
theorem ideal_spectrum (stable : Stable s) (I : Set RealSet) (truth : s.truth ∈ I)
    (down : ∀ A B, Red A B → B ∈ I → A ∈ I)
    (sup : ∀ A B, A ∈ I → B ∈ I → join A B ∈ I) :
    (∃ X ∈ I, A ∈ family s X) ↔ A ∈ I ∧ ¬Defined s A := by
  constructor
  · rintro ⟨X,hx,h⟩
    exact ⟨down _ _ (reduce_many (relative_many s h).1 (join_right _ _) (join_left _ _))
      (sup _ _ truth hx),not_defined s h⟩
  · rintro ⟨ha,hn⟩
    exact ⟨_,sup _ _ ha truth,(truth_test s stable (join_right _ _)).mpr ⟨join_left _ _,hn⟩⟩

theorem patch (b : ℕ) (h : ∀ n > b, n ∈ A ↔ n ∈ B) (cb : Red B X) : Red A X := by
  let F := fun i n => if n < i then bits A n else bits B n
  have c (i) : C X (F i) := by
    induction i with
    | zero => simpa [F,Red] using cb
    | succ i ih =>
      exact (C.input.test (.const i) (.const (bits A i)) ih).congr (g := F (i+1)) fun n => by
        unfold F
        split_ifs <;> subst_vars <;> first | rfl | omega
  apply (c (b+1)).congr (g := bits A)
  intro n
  unfold F
  split
  · rfl
  · simp [bits,h n (by omega)]

theorem finite_window (X : RealSet) (A : RealSet) (b : ℕ) :
    ∃ B ∈ family s X, ∀ n ≤ b, n ∈ B ↔ n ∈ A := by
  let a := fun n => if n ∈ A then s.no else s.yes
  let v := fun i n => if n < i then a n else n-(b+1)
  have c (i) : C X (v i) := by
    induction i with
    | zero => simpa [v] using (C.input.sub (C.const (b+1)) : C X _)
    | succ i ih =>
      exact (C.input.test (.const i) (.const (a i)) ih).congr (g := v (i+1)) fun n => by
        unfold v
        split_ifs <;> subst_vars <;> first | rfl | omega
  refine ⟨_,⟨_,c (b+1),fun i => ⟨i+(b+1),by simp [v]⟩,rfl⟩,?_⟩
  intro n le
  by_cases hn : n ∈ A <;> simp [diag,v,a,show n < b+1 by omega,hn,s.yesOK,s.noOK]

/-- Recode a realization using translations of meanings and negative instances. -/
theorem recode (t : SyntaxData) (tr inst : Fn) (ct : C X tr) (ci : C X inst)
    (ht : ∀ a n, t.sat a n ↔ s.sat (tr a) n)
    (hi : ∀ a, a ∈ s.truth ↔ inst a ∈ t.truth) :
    family s X ⊆ family t X := by
  intro U hu
  obtain ⟨⟨q,cq,hq⟩,w,cw,hw⟩ := (exact_test s).mp hu
  refine (exact_test t).mpr ⟨⟨_,ci.comp cq,fun n => (hq n).trans (hi _)⟩,
    _,cw.comp ((ct.comp C.left).pair C.right),?_⟩
  intro a b
  simpa only [L,R,unpair_pair,disagree,ht] using hw (tr a) b
end
end FVLT.Oracle
