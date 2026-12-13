import FVLT.Separation
/-! A concrete indexing of the eight constructors of Nat.RecursiveIn.
The query jump stores the oracle, positive program tests and their existential tails. -/
namespace FVLT.Oracle
open Nat
noncomputable section
variable (X : RealSet)

theorem smallL (n : ℕ) : L n ≤ n := by
  simpa [L] using Nat.left_le_pair (L n) (R n)
theorem smallR (n : ℕ) : R n ≤ n := by
  simpa [R] using Nat.right_le_pair (L n) (R n)

def run : ℕ → (ℕ →. ℕ)
  | 0 => fun _ => 0
  | n+1 =>
    let f := run (L (R n))
    let g := run (R (R n))
    match L n with
    | 0 => Nat.succ
    | 1 => fun a => (unpair a).1
    | 2 => fun a => (unpair a).2
    | 3 => ask X
    | 4 => fun a => Nat.pair <$> f a <*> g a
    | 5 => fun a => g a >>= f
    | 6 => fun p =>
      let (a,k) := unpair p
      k.rec (f a) fun y prev => do
        let i ← prev
        g (pair a (pair y i))
    | _+7 => fun a => Nat.rfind fun i => (fun m => m = 0) <$> f (pair a i)
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_of_le ((smallL _).trans (smallR _))
  · exact Nat.lt_succ_of_le ((smallR _).trans (smallR _))

theorem run_recursive (i : ℕ) : Nat.RecursiveIn {ask X} (run X i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => rw [run]; exact .zero
    | succ n =>
      have a := ih (L (R n)) (Nat.lt_succ_of_le ((smallL _).trans (smallR _)))
      have b := ih (R (R n)) (Nat.lt_succ_of_le ((smallR _).trans (smallR _)))
      rw [run]
      split
      · exact .succ
      · exact .left
      · exact .right
      · exact .oracle _ (Set.mem_singleton _)
      · exact .pair a b
      · exact .comp a b
      · exact .prec a b
      · exact .rfind a

theorem has_code {f : ℕ →. ℕ} (hf : Nat.RecursiveIn {ask X} f) :
    ∃ i, run X i = f := by
  induction hf with
  | zero => exact ⟨0,by rw [run]⟩
  | succ => exact ⟨pair 0 0 + 1,by rw [run]; simp only [L,unpair_pair]⟩
  | left => exact ⟨pair 1 0 + 1,by rw [run]; simp only [L,unpair_pair]; rfl⟩
  | right => exact ⟨pair 2 0 + 1,by rw [run]; simp only [L,unpair_pair]; rfl⟩
  | oracle g hg =>
    have e : g = ask X := hg
    exact ⟨pair 3 0 + 1,by rw [run]; simp only [L,unpair_pair,e]; rfl⟩
  | pair _ _ a b =>
    obtain ⟨i,rfl⟩ := a
    obtain ⟨j,rfl⟩ := b
    exact ⟨pair 4 (pair i j)+1,by rw [run]; simp only [L,R,unpair_pair]; rfl⟩
  | comp _ _ a b =>
    obtain ⟨i,rfl⟩ := a
    obtain ⟨j,rfl⟩ := b
    exact ⟨pair 5 (pair i j)+1,by rw [run]; simp only [L,R,unpair_pair]; rfl⟩
  | prec _ _ a b =>
    obtain ⟨i,rfl⟩ := a
    obtain ⟨j,rfl⟩ := b
    exact ⟨pair 6 (pair i j)+1,by rw [run]; simp only [L,R,unpair_pair]; rfl⟩
  | rfind _ a =>
    obtain ⟨i,rfl⟩ := a
    exact ⟨pair 7 (pair i 0)+1,by rw [run]; simp only [L,R,unpair_pair]; rfl⟩

def rows (i : ℕ) : RealSet := {n | 1 ∈ run X i n}

theorem rows_cover (A : RealSet) (h : Red A X) : ∃ i, rows X i = A := by
  obtain ⟨i,hi⟩ := has_code X h
  refine ⟨i,?_⟩
  ext n
  by_cases hn : n ∈ A <;> simp [rows,hi,bits,bit,hn]

def jump : RealSet := join X (join {z | R z ∈ rows X (L z)} {z | high (rows X) (L z) (R z)})

theorem below_jump : Red X (jump X) := join_left _ _
theorem jump_queries : Queries (jump X) (rows X) :=
  ⟨C.lift (join_left _ _) (join_right _ _),C.lift (join_right _ _) (join_right _ _)⟩

theorem jump_growth (s : SyntaxData) :
    family s X ⊂ family s (jump X) ∧
    ∃ A ∈ family s (jump X), A ∉ family s X ∧ Red s.truth A ∧ Red A (join s.truth (jump X)) :=
  strict_growth s (jump_queries X) (below_jump X) (rows_cover X)
end
end FVLT.Oracle
