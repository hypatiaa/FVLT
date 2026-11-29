import FVLTCoprimeHasseV1

/-! Kernel I.3: tagged copies of a positive atom, with unchanged order/graph.
Orientation is supplied separately, not inferred from the copied combinatorics. -/
namespace FVLT.SignedSheetV1
open DivisorAtlasV1 HasseGraphV1 HasseDistanceV1 OmegaV1

inductive Sheet where
  | positive | negative
  deriving DecidableEq

instance : Fintype Sheet := ⟨{.positive,.negative},by intro s; cases s <;> simp⟩

def flip : Sheet → Sheet
  | .positive => .negative
  | .negative => .positive

@[simp] theorem flip_flip (s : Sheet) : flip (flip s) = s := by cases s <;> rfl
theorem flip_ne (s : Sheet) : flip s ≠ s := by cases s <;> decide

structure Vertex (s : Sheet) (N : ℕ) where
  divisor : Divisor N
  deriving DecidableEq

@[ext] theorem Vertex.ext {s : Sheet} {N : ℕ} {d e : Vertex s N}
    (h : d.divisor = e.divisor) : d = e := by cases d; cases e; cases h; rfl

def forgetEquiv (s : Sheet) (N : ℕ) : Vertex s N ≃ Divisor N where
  toFun := Vertex.divisor
  invFun := Vertex.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance (s : Sheet) (N : ℕ) : PartialOrder (Vertex s N) :=
  PartialOrder.lift Vertex.divisor (fun _ _ h => Vertex.ext h)

def forgetOrderIso (s : Sheet) (N : ℕ) : Vertex s N ≃o Divisor N where
  toEquiv := forgetEquiv s N
  map_rel_iff' := Iff.rfl

def sheetOrderIso (s t : Sheet) (N : ℕ) : Vertex s N ≃o Vertex t N :=
  (forgetOrderIso s N).trans (forgetOrderIso t N).symm

theorem sheet_cover_iff (s t : Sheet) (N : ℕ) (d e : Vertex s N) :
    CovBy (sheetOrderIso s t N d) (sheetOrderIso s t N e) ↔ CovBy d e :=
  apply_covBy_apply_iff (sheetOrderIso s t N)

def sheetGraph (s : Sheet) (N : ℕ) [NeZero N] : SimpleGraph (Vertex s N) where
  Adj d e := (graph N).Adj d.divisor e.divisor
  symm := ⟨by intro d e h; exact h.symm⟩
  loopless := ⟨by intro d h; exact (graph N).loopless.irrefl d.divisor h⟩

def forgetGraphIso (s : Sheet) (N : ℕ) [NeZero N] : sheetGraph s N ≃g graph N where
  toEquiv := forgetEquiv s N
  map_rel_iff' := Iff.rfl

def sheetGraphIso (s t : Sheet) (N : ℕ) [NeZero N] : sheetGraph s N ≃g sheetGraph t N :=
  (forgetGraphIso s N).trans (forgetGraphIso t N).symm

noncomputable instance (s : Sheet) (N : ℕ) [NeZero N] : Fintype (Vertex s N) :=
  Fintype.ofEquiv (Divisor N) (forgetEquiv s N).symm

theorem sheet_card (s : Sheet) (N : ℕ) [NeZero N] :
    Fintype.card (Vertex s N) = Fintype.card (Divisor N) :=
  Fintype.card_congr (forgetEquiv s N)

theorem equal_sheet_card (N : ℕ) [NeZero N] :
    Fintype.card (Vertex .positive N) = Fintype.card (Vertex .negative N) := by
  rw [sheet_card,sheet_card]

def sheetRank {s : Sheet} {N : ℕ} (d : Vertex s N) : ℕ := rank d.divisor

theorem rank_transport (s t : Sheet) (N : ℕ) (d : Vertex s N) :
    sheetRank (sheetOrderIso s t N d) = sheetRank d := rfl

theorem rank_bound {s : Sheet} {N : ℕ} [NeZero N] (d : Vertex s N) :
    sheetRank d ≤ omega N := rank_le_atom (NeZero.ne N) d.divisor

def atomIndex (s : Sheet) (N : ℕ) : ℤ :=
  match s with
  | .positive => N
  | .negative => -(N:ℤ)

theorem flip_index (s : Sheet) (N : ℕ) : atomIndex (flip s) N = -atomIndex s N := by
  cases s <;> simp [atomIndex,flip]

theorem index_ne_zero (s : Sheet) (N : ℕ) [NeZero N] : atomIndex s N ≠ 0 := by
  cases s <;> simp [atomIndex,NeZero.ne N]

end FVLT.SignedSheetV1
