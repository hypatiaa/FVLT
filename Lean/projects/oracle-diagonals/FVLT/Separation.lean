import FVLT.Realization
namespace FVLT.Oracle
open Nat Function
open scoped Classical
noncomputable section
variable {X Y A B : RealSet} (s : SyntaxData)

theorem reduce_many (h : Many X A B) (x : Red X Y) (b : Red B Y) : Red A Y := by
  obtain ⟨q,cq,hq⟩ := h
  exact ((cq.lift x).mem b).congr (fun n => (hq n).symm)

def join (X Y : RealSet) : RealSet :=
  {n | if n % 2 = 0 then n/2 ∈ X else n/2 ∈ Y}

theorem join_left (X Y : RealSet) : Red X (join X Y) := by
  apply D.congr ((C.input.add C.input).mem (C.query (join X Y)))
  intro n
  simp only [join, Set.mem_ofPred_eq]
  rw [ite_eq_left (by omega),show (n+n)/2 = n by omega]

theorem join_right (X Y : RealSet) : Red Y (join X Y) := by
  apply D.congr (((C.input.add C.input).add (.const 1)).mem (C.query (join X Y)))
  intro n
  simp only [join, Set.mem_ofPred_eq]
  rw [ite_eq_right (by omega),show (n+n+1)/2 = n by omega]

theorem join_le (a : Red A X) (b : Red B X) : Red (join A B) X := by
  have h := ((C.input.mod 2).test (.const 0) (C.comp a (C.input.div 2))
    (C.comp b (C.input.div 2)))
  exact h.congr (g := bits (join A B)) fun n => by
    by_cases hh : n % 2 = 0 <;> simp [join,bits,hh]

theorem join_equivalence (h : A ∈ family s X) :
    Red (join A X) (join s.truth X) ∧ Red (join s.truth X) (join A X) := by
  obtain ⟨f,g⟩ := relative_many s h
  exact ⟨join_le (reduce_many f (join_right _ _) (join_left _ _)) (join_right _ _),
    join_le (reduce_many g (join_right _ _) (join_left _ _)) (join_right _ _)⟩

def Unbounded (B : RealSet) := ∀ b : ℕ, ∃ n > b, n ∈ B
abbrev Rows := ℕ → RealSet
def high (W : Rows) (i b : ℕ) := ∃ n, b < n/2 ∧ n ∈ W i
structure Queries (Y : RealSet) (W : Rows) : Prop where
  member : D Y (fun z => R z ∈ W (L z))
  tail : D Y (fun z => high W (L z) (R z))

/-- Record the parity rejected in each pair. Requirements are handled in
increasing order of pair index, so a ceiling search recovers the decision. -/
theorem immune_selector {W : Rows} (q : Queries Y W) :
    ∃ col, C Y col ∧ (∀ j, col j < 2) ∧
      ∀ i, Unbounded (W i) → ∃ n ∈ W i, n%2 = col (n/2) := by
  let P := fun z n => R z < n/2 ∧ (¬high W (L z) (R z) ∨ n ∈ W (L z))
  have tail : D Y (fun z => high W (L (L z)) (R (L z))) :=
    C.comp q.tail C.left
  have mem : D Y (fun z => R z ∈ W (L (L z))) := by
    have h := C.comp q.member ((C.left.comp C.left).pair C.right)
    simpa [D,L,R] using h
  have test : D Y (fun z => P (L z) (R z)) :=
    ((C.right.comp C.left).lt (C.right.div 2)).and (tail.not.or mem)
  have tot (z) : ∃ n, P z n := by
    by_cases h : high W (L z) (R z)
    · obtain ⟨n,lt,w⟩ := h
      exact ⟨n,lt,Or.inr w⟩
    · exact ⟨2*R z+2,by omega,Or.inl h⟩
  obtain ⟨w,cw,hw⟩ := search test tot
  let next := fun i a => w (pair i (a/2))
  let u := Nat.rec (motive := fun _ => ℕ) 0 next
  have cu : C Y u := iterate 0 next (cw.comp (C.left.pair (C.right.div 2)))
  have step (i : ℕ) : u i / 2 < u (i+1) / 2 ∧
      (¬ high W i (u i/2) ∨ u (i+1) ∈ W i) := by
    simpa only [P,L,R,unpair_pair] using (hw (pair i (u i/2))).1
  have inc : StrictMono (fun i => u i/2) := strictMono_nat_of_lt_succ fun i => (step i).1
  obtain ⟨g,cg,hg,_⟩ := ceiling_search (cu.div 2) inc
  refine ⟨_,(cu.comp cg).mod 2,fun j => Nat.mod_lt _ (by decide),fun i hi => ?_⟩
  obtain ⟨m,hm,hem⟩ := hi (u i+2)
  have hh : high W i (u i/2) := ⟨m,by omega,hem⟩
  refine ⟨u (i+1),(step i).2.resolve_left (not_not.mpr hh),?_⟩
  rw [hg (i+1)]

/-- Use even-numbered pairs for surjectivity, odd-numbered pairs for truth. -/
def schedule (col : Fn) (n : ℕ) : ℕ :=
  if n%2 = col (n/2) then s.yes else
    if n/2%2 = 0 then n/4 else s.deny (n/4)

theorem schedule_spec {col : Fn} (cc : C Y col) (hc : ∀ j, col j < 2) :
    diag s (schedule s col) ∈ family s Y ∧
    Red s.truth (diag s (schedule s col)) ∧
    ∀ n ∈ diag s (schedule s col), n%2 ≠ col (n/2) := by
  have cf : C Y (schedule s col) :=
    (C.input.mod 2).test (cc.comp (C.input.div 2)) (.const s.yes)
      (((C.input.div 2).mod 2).test (.const 0) (C.input.div 4)
        ((s.denyC Y).comp (C.input.div 4)))
  have onto (i : ℕ) : ∃ n, schedule s col n = i := by
    let n := 4*i+(1-col (2*i))
    have h := hc (2*i)
    refine ⟨n,?_⟩
    unfold schedule
    rw [show n/2 = 2*i by unfold n; omega,ite_eq_right (by unfold n; omega),
      ite_eq_left (by omega),show n/4 = i by unfold n; omega]
  refine ⟨⟨_,cf,onto,rfl⟩,?_,?_⟩
  · let B := diag s (schedule s col)
    have c : C B (fun i => 4*i+2) :=
      ((((C.input.add C.input).add C.input).add C.input).add (.const 2)).congr
        fun _ => by omega
    apply D.congr ((c.mem (C.query B)).or ((c.add (.const 1)).mem (C.query B)))
    intro i
    have h := hc (2*i+1)
    have h0 : (4*i+2)/2 = 2*i+1 := by omega
    have h1 : (4*i+2+1)/2 = 2*i+1 := by omega
    simp only [B,diag,Set.mem_ofPred_eq,schedule,h0,h1,
      show (4*i+2)%2 = 0 by omega,show (4*i+2+1)%2 = 1 by omega,
      show (2*i+1)%2 = 1 by omega,show (4*i+2)/4 = i by omega,
      show (4*i+2+1)/4 = i by omega]
    rcases (show col (2*i+1) = 0 ∨ col (2*i+1) = 1 by omega) with e|e <;>
      simp [e,s.yesOK,s.denyOK]
  · intro n hn he
    exact hn (by simp [schedule,he,s.yesOK])

theorem separate {W : Rows} (q : Queries Y W) :
    ∃ A ∈ family s Y, Red s.truth A ∧ Red A (join s.truth Y) ∧
      ∀ i, Unbounded (W i) → ¬ W i ⊆ A := by
  obtain ⟨col,cc,hc,avoid⟩ := immune_selector q
  obtain ⟨m,r,miss⟩ := schedule_spec s cc hc
  refine ⟨_,m,r,reduce_many (relative_many s m).1 (join_right _ _) (join_left _ _),?_⟩
  intro i hi sub
  obtain ⟨n,hn,he⟩ := avoid i hi
  exact miss n (sub hn) he

theorem strict_growth {W : Rows} (q : Queries Y W) (xy : Red X Y)
    (covers : ∀ B, Red B X → ∃ i, W i = B) :
    family s X ⊂ family s Y ∧
    ∃ A ∈ family s Y, A ∉ family s X ∧ Red s.truth A ∧ Red A (join s.truth Y) := by
  obtain ⟨A,ha,r,t,avoid⟩ := separate s q
  have hn : A ∉ family s X := by
    intro hx
    obtain ⟨B,cb,sub,inf⟩ := infinite_subset s hx
    obtain ⟨i,rfl⟩ := covers B cb
    exact avoid i inf sub
  exact ⟨⟨family_mono s xy,fun back => hn (back ha)⟩,A,ha,hn,r,t⟩
end
end FVLT.Oracle
