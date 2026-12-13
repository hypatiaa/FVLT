import FVLT.Truth
/-! A concrete numbering by positive finite-jump program queries, with closed
queries and syntactic padding. The truth oracle is the complement of the effective
join of the levels. See README for the external comparison with first-order syntax. -/
namespace FVLT.Oracle
open Nat
noncomputable section
def level : ℕ → RealSet
  | 0 => {0}
  | n+1 => jump (level n)
def T : RealSet := {z | R z ∉ level (L z)}
def Ar (A : RealSet) := ∃ i, Red A (level i)
def twice (a : ℕ) := a+a
def addr (a n : ℕ) := twice (twice (pair a n)) + 1
def tailAddr (a b : ℕ) := twice (twice (pair a b)) + 3
theorem C.tw {X : RealSet} {f : Fn} (h : C X f) : C X (fun n => twice (f n)) := h.add h

theorem read_row (i a n : ℕ) : addr a n ∈ level (i+1) ↔ n ∈ rows (level i) a := by
  let p := pair a n
  have h0 : addr a n % 2 = 1 := by unfold addr twice; omega
  have h1 : addr a n / 2 = p+p := by unfold addr twice p; omega
  have h2 : (p+p)%2 = 0 := by omega
  have h3 : (p+p)/2 = p := by omega
  simp only [level,jump,join,Set.mem_ofPred_eq,h0,h1,h2,h3]
  simp [p,L,R]

theorem read_tail (i a n : ℕ) :
    tailAddr a n ∈ level (i+1) ↔ high (rows (level i)) a n := by
  let p := pair a n
  have h0 : tailAddr a n % 2 = 1 := by unfold tailAddr twice; omega
  have h1 : tailAddr a n / 2 = p+p+1 := by unfold tailAddr twice p; omega
  have h2 : (p+p+1)%2 = 1 := by omega
  have h3 : (p+p+1)/2 = p := by omega
  simp only [level,jump,join,Set.mem_ofPred_eq,h0,h1,h2,h3]
  simp [p,L,R]

def raw (z n : ℕ) := pair (L z+1) (addr (R z) n)
def coord (a n : ℕ) :=
  if L (L a) = 0 then raw (R (L a)) n else R (L a)
def sat (a n : ℕ) := R (coord a n) ∈ level (L (coord a n))
def closed (v : ℕ) := pair (pair 1 v) 0
def code (i a : ℕ) := pair (pair 0 (pair i a)) 0

theorem sat_closed (z n : ℕ) : sat (closed z) n ↔ R z ∈ level (L z) := by
  simp [sat,closed,coord,L,R]
theorem sat_code (i a n : ℕ) : sat (code i a) n ↔ n ∈ rows (level i) a := by
  simpa [sat,code,coord,raw,L,R] using read_row i a n

def arith : SyntaxData where
  sat := sat
  truth := T
  ground z := coord (L z) (R z)
  deny := closed
  pad z := pair (L (L z)) (R z)
  yes := closed (pair 0 0)
  no := closed (pair 0 1)
  groundC X := by
    have x : C X (fun z => R (L (L z))) := C.right.comp (C.left.comp C.left)
    exact (C.left.comp (C.left.comp C.left)).test (.const 0)
      (((C.left.comp x).add (.const 1)).pair
        ((((C.right.comp x).pair C.right).tw.tw).add (.const 1))) x
  denyC _ := ((C.const 1).pair C.input).pair (.const 0)
  padC _ := (C.left.comp C.left).pair C.right
  groundOK a n := by simp [T,sat,L,R]
  denyOK a n := by simp [sat_closed,T]
  padOK a i n := by simp [sat,coord,L,R]
  large a b := ⟨b+1,by simpa [L,R] using lt_of_lt_of_le (Nat.lt_succ_self b) (Nat.right_le_pair (L a) (b+1))⟩
  yesOK n := by simp [sat_closed,L,R,level]
  noOK n := by simp [sat_closed,L,R,level]

theorem ar_of_row (i a : ℕ) : Ar (rows (level i) a) := by
  refine ⟨i+1,?_⟩
  have h : C (level (i+1)) (fun n => addr a n) :=
    (((C.const a).pair C.input).tw.tw).add (.const 1)
  exact (h.mem (C.query _)).congr (read_row i a)

theorem meaning_ar (a : ℕ) : Ar {n | sat a n} := by
  by_cases h : L (L a) = 0
  · have he : {n | sat a n} = rows (level (L (R (L a)))) (R (R (L a))) := by
      ext n
      simpa [sat,coord,h,raw,L,R] using read_row (L (R (L a))) (R (R (L a))) n
    rw [he]
    exact ar_of_row _ _
  · refine ⟨0,?_⟩
    exact (C.const (bit (R (R (L a)) ∈ level (L (R (L a)))))).congr
      (g := bits {n | sat a n}) (fun n => by simp [bits,sat,coord,h])

theorem arith_definable (A : RealSet) : Defined arith A ↔ Ar A := by
  constructor
  · rintro ⟨a,ha⟩
    rw [show A = {n | sat a n} from Set.ext ha]
    exact meaning_ar a
  · rintro ⟨i,hi⟩
    obtain ⟨a,rfl⟩ := rows_cover _ A hi
    exact ⟨code i a,fun n => (sat_code i a n).symm⟩

theorem arith_stable : Stable arith := by
  intro A a b h
  obtain ⟨i,hi⟩ := meaning_ar a
  exact (arith_definable A).mpr ⟨i,patch (B := {n | sat a n}) (A := A) (X := level i) b h hi⟩

theorem below_T (i : ℕ) : Red (level i) T := by
  have h := (((C.const i).pair C.input).mem (C.query T)).not
  exact h.congr (q := fun n => n ∈ level i) fun n => by simp [T,L,R]

def allRows (z : ℕ) := rows (level (L z)) (R z)
theorem truth_queries : Queries T allRows := by
  have i : C T (fun z => L (L z) + 1) := (C.left.comp C.left).add (.const 1)
  have p := ((C.right.comp (C.left (X := T))).pair C.right).tw.tw
  constructor
  · apply ((i.pair (p.add (.const 1))).mem (C.query T)).not.congr
    intro z
    simpa [T,allRows,addr,L,R] using read_row (L (L z)) (R (L z)) (R z)
  · apply ((i.pair (p.add (.const 3))).mem (C.query T)).not.congr
    intro z
    simpa [T,allRows,tailAddr,L,R,high] using read_tail (L (L z)) (R (L z)) (R z)

theorem truth_separation :
    (⋃ n, family arith (level n)) ⊂ family arith T ∧
    ∃ A ∈ family arith T, A ∉ (⋃ n, family arith (level n)) ∧ Red T A ∧ Red A T := by
  obtain ⟨A,ha,r,_,avoid⟩ := separate arith truth_queries
  have hn : A ∉ (⋃ n, family arith (level n)) := by
    intro h
    obtain ⟨n,hm⟩ := Set.mem_iUnion.mp h
    obtain ⟨B,cb,sub,inf⟩ := infinite_subset arith hm
    obtain ⟨i,rfl⟩ := rows_cover _ B cb
    have e : allRows (pair n i) = rows (level n) i := by simp [allRows,L,R]
    exact avoid (pair n i) (e.symm ▸ inf) (by rw [e]; exact sub)
  exact ⟨⟨Set.iUnion_subset (fun n => family_mono arith (below_T n)),fun back => hn (back ha)⟩,
    A,ha,hn,r,reduce_many (relative_many arith ha).1 (C.query T) (C.query T)⟩

theorem finite_separation (n : ℕ) :
    family arith (level n) ⊂ family arith (level (n+1)) ∧
    ∃ A ∈ family arith (level (n+1)), A ∉ family arith (level n) ∧ Red T A ∧ Red A T := by
  obtain ⟨inc,A,ha,hn,r,_⟩ := jump_growth (level n) arith
  exact ⟨inc,A,ha,hn,r,reduce_many (relative_many arith ha).1 (below_T (n+1)) (C.query T)⟩

theorem above_truth {X A : RealSet} (h : Red T X) :
    A ∈ family arith X ↔ Red A X ∧ ¬ Ar A := by
  rw [truth_test arith arith_stable h,arith_definable]
end
end FVLT.Oracle
