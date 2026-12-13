import FVLT.Relative

/-! Effective syntax interface. Formula codes use a bijective numbering by naturals.
No predicate in the language has access to the listing oracle. -/
namespace FVLT.Oracle
open Nat Function
open scoped Classical
noncomputable section
structure SyntaxData where
  sat : ℕ → ℕ → Prop
  truth : RealSet
  ground : Fn
  deny : Fn
  pad : Fn
  yes : ℕ
  no : ℕ
  groundC : ∀ X, C X ground
  denyC : ∀ X, C X deny
  padC : ∀ X, C X pad
  groundOK : ∀ a n, ground (pair a n) ∈ truth ↔ ¬sat a n
  denyOK : ∀ a n, sat (deny a) n ↔ a ∉ truth
  padOK : ∀ a i n, sat (pad (pair a i)) n ↔ sat a n
  large : ∀ a b, ∃ i, b < pad (pair a i)
  yesOK : ∀ n, sat yes n
  noOK : ∀ n, ¬sat no n

variable (s : SyntaxData) {X Y A : RealSet} {f : Fn}
def diag (f : Fn) : RealSet := {n | ¬s.sat (f n) n}
def family (X : RealSet) : Set RealSet := {A | ∃ f, C X f ∧ Surjective f ∧ diag s f = A}
def Many (X A B : RealSet) := ∃ q, C X q ∧ ∀ n, n ∈ A ↔ q n ∈ B
def disagree (A : RealSet) (a n : ℕ) := n ∈ A ↔ ¬s.sat a n
def Selector (X A : RealSet) :=
  ∃ w, C X w ∧ ∀ a b, b < w (pair a b) ∧ disagree s A a (w (pair a b))

theorem family_mono (h : Red X Y) : family s X ⊆ family s Y := by
  rintro _ ⟨f,c,u,rfl⟩
  exact ⟨f,c.lift h,u,rfl⟩

theorem omission (h : A ∈ family s X) (a : ℕ) : A ≠ {n | s.sat a n} := by
  obtain ⟨f,_,onto,rfl⟩ := h
  obtain ⟨n,rfl⟩ := onto a
  intro he
  exact iff_not_self (show s.sat (f n) n ↔ n ∈ diag s f from
    Set.ext_iff.mp he.symm n)

theorem inverse_search (c : C X f) (u : Surjective f) :
    ∃ g, C X g ∧ ∀ a, f (g a) = a := by
  obtain ⟨g,cg,hg⟩ := search (P := fun a i => f i = a) ((c.comp C.right).eq .left) u
  exact ⟨g,cg,fun a => (hg a).1⟩

theorem relative_many (h : A ∈ family s X) :
    Many X A s.truth ∧ Many X s.truth A := by
  obtain ⟨f,c,u,rfl⟩ := h
  obtain ⟨g,cg,hg⟩ := inverse_search c u
  refine ⟨⟨_,(s.groundC X).comp (c.pair .input),fun n => (s.groundOK _ _).symm⟩,
    ⟨_,cg.comp (s.denyC X),?_⟩⟩
  intro n
  simp [diag,hg,s.denyOK]

theorem selector_of_listing (h : A ∈ family s X) : Selector s X A := by
  obtain ⟨f,c,u,rfl⟩ := h
  have bounded (b : ℕ) : ∃ m, ∀ j ≤ b, f j ≤ m := by
    induction b with
    | zero => exact ⟨f 0,fun j hj => by simp [Nat.eq_zero_of_le_zero hj]⟩
    | succ b ih =>
      obtain ⟨m,hm⟩ := ih
      refine ⟨max m (f (b+1)),fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le hj with rfl|lt
      · exact le_max_right _ _
      · exact (hm j (by omega)).trans (le_max_left _ _)
  let P := fun z t => R z < L t ∧ f (L t) = s.pad (pair (L z) (R t))
  have d : D X (fun z => P (L z) (R z)) :=
    ((C.right.comp C.left).lt (C.left.comp C.right)).and
      ((c.comp (C.left.comp C.right)).eq ((s.padC X).comp
        ((C.left.comp C.left).pair (C.right.comp C.right))))
  have tot (z) : ∃ t, P z t := by
    obtain ⟨m,hm⟩ := bounded (R z)
    obtain ⟨i,hi⟩ := s.large (L z) m
    obtain ⟨j,hj⟩ := u (s.pad (pair (L z) i))
    have lt := lt_of_not_ge (fun h => hi.not_ge (hj ▸ hm j h : s.pad (pair (L z) i) ≤ m))
    exact ⟨pair j i,by simpa [P,L,R] using And.intro lt hj⟩
  obtain ⟨g,cg,hg⟩ := search d tot
  refine ⟨_,C.left.comp cg,fun a b => ?_⟩
  have hv := (hg (pair a b)).1
  simp only [P,L,R,unpair_pair] at hv
  exact ⟨hv.1,by simp [diag,disagree,L,hv.2,s.padOK]⟩

theorem reserve {w : Fn} (cw : C X w)
    (hw : ∀ a b, b < w (pair a b) ∧ disagree s A a (w (pair a b))) :
    ∃ k, C X k ∧ StrictMono k ∧ ∀ i, disagree s A i (k i) := by
  let step := fun i prev => w (pair (i+1) prev)
  let k := Nat.rec (motive := fun _ => ℕ) (w (pair 0 0)) step
  have ck : C X k := iterate _ step (cw.comp ((C.left.add (.const 1)).pair .right))
  refine ⟨k,ck,strictMono_nat_of_lt_succ (fun i => (hw (i+1) (k i)).1),?_⟩
  rintro (_ | i)
  · exact (hw 0 0).2
  · exact (hw (i+1) (k i)).2

theorem ceiling_search {k : Fn} (ck : C X k) (inc : StrictMono k) :
    ∃ g, C X g ∧ (∀ i, g (k i) = i) ∧ ∀ n, n ≤ k (g n) := by
  have d : D X (fun z => L z ≤ k (R z)) :=
    ((ck.comp C.right).lt C.left).not.congr fun _ => not_lt
  obtain ⟨g,cg,hg⟩ := search (P := fun n i => n ≤ k i) d
    (fun n => ⟨n,inc.id_le n⟩)
  refine ⟨g,cg,fun i => le_antisymm ?_ (inc.le_iff_le.mp (hg (k i)).1),fun n => (hg n).1⟩
  exact le_of_not_gt fun h => (hg (k i)).2 i h le_rfl

theorem exact_test :
    A ∈ family s X ↔ Many X A s.truth ∧ Selector s X A := by
  refine ⟨fun h => ⟨(relative_many s h).1,selector_of_listing s h⟩,?_⟩
  rintro ⟨⟨q,cq,hq⟩,w,cw,hw⟩
  obtain ⟨k,ck,inc,hk⟩ := reserve s cw hw
  obtain ⟨g,cg,gi,_⟩ := ceiling_search ck inc
  let f := fun n => if k (g n) = n then g n else s.deny (q n)
  have cf : C X f := (ck.comp cg).test C.input cg ((s.denyC X).comp cq)
  refine ⟨f,cf,fun i => ⟨k i,by simp [f,gi]⟩,?_⟩
  ext n
  by_cases h : k (g n) = n
  · have hh := hk (g n)
    unfold disagree at hh
    rw [h] at hh
    simpa [diag,f,h] using hh.symm
  · simp [diag,f,h,s.denyOK,hq]

theorem constant_subset (h : A ∈ family s X) (a : ℕ) {U : RealSet}
    (hu : ∀ n, disagree s A a n → n ∈ U) :
    ∃ B : RealSet, Red B X ∧ B ⊆ U ∧ ∀ b : ℕ, ∃ n > b, n ∈ B := by
  obtain ⟨w,cw,hw⟩ := selector_of_listing s h
  let k := Nat.rec (motive := fun _ => ℕ) 0 (fun _ prev => w (pair a prev))
  have ck : C X k := iterate 0 (fun _ prev => w (pair a prev))
    (cw.comp ((C.const a).pair C.right))
  have inc : StrictMono k := strictMono_nat_of_lt_succ fun i => (hw a (k i)).1
  let j := fun i => k (i+1)
  have cj : C X j := ck.comp (C.input.add (.const 1))
  have ij : StrictMono j := inc.comp (fun _ _ lt => Nat.succ_lt_succ lt)
  obtain ⟨g,cg,hg,_⟩ := ceiling_search cj ij
  refine ⟨Set.range j,?_,?_,fun b => ⟨j (b+1),lt_of_lt_of_le (Nat.lt_succ_self b) (ij.id_le (b+1)),⟨b+1,rfl⟩⟩⟩
  · apply D.congr ((cj.comp cg).eq C.input)
    intro n
    exact ⟨fun he => ⟨_,he⟩,by rintro ⟨i,rfl⟩; rw [hg]⟩
  · rintro _ ⟨i,rfl⟩
    exact hu _ (hw a (k i)).2

theorem infinite_subset (h : A ∈ family s X) :
    ∃ B : RealSet, Red B X ∧ B ⊆ A ∧ ∀ b : ℕ, ∃ n > b, n ∈ B :=
  constant_subset s h s.no fun n d => d.mpr (s.noOK n)

theorem infinite_complement (h : A ∈ family s X) :
    ∃ B : RealSet, Red B X ∧ B ⊆ Aᶜ ∧ ∀ b : ℕ, ∃ n > b, n ∈ B :=
  constant_subset s h s.yes fun n d hn => d.mp hn (s.yesOK n)
end
end FVLT.Oracle
