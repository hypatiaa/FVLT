import FVLT.RawBridge

/-! Translate the actual coded successor into the two-sorted coded successor.
Each source variable retains its index in the real sort. -/
namespace FVLT.PrimeBoundary.Hierarchy.Constructible

open FVLT.PrimeBoundary.Hierarchy.Arith
open FVLT.PrimeBoundary.Hierarchy.Constructible.Discipline
open Coding (s2Both s2AllNat s2Iff holds2_s2Both holds2_s2AllNat holds2_s2Iff)
open scoped Classical

noncomputable section

lemma l1Mem_iff_exists_codeHF (B C : Set ℕ) :
    L1mem B C ↔ ∃ x : ℕ, B = codeHF x ∧ x ∈ C := by
  constructor
  · rintro ⟨h, hx⟩
    refine ⟨pack h.toFinset, ?_, hx⟩
    apply Set.ext
    intro m
    change m ∈ B ↔ hfMem m (pack h.toFinset)
    simp only [mem_pack, Set.Finite.mem_toFinset]
  · rintro ⟨x, rfl, hx⟩
    refine ⟨codeHF_finite x, ?_⟩
    simpa only [pack_codeHF] using hx

/-- Extensional equality of two real slots; natural slot 2 is local. -/
def l1RealEqS2 (i j : ℕ) : S2Formula :=
  s2AllNat 2 (s2Iff (.mem 2 i) (.mem 2 j))

lemma holds2_l1RealEqS2 (v : ℕ → ℕ) (V : ℕ → Set ℕ) (i j : ℕ) :
  holds2 v V (l1RealEqS2 i j) ↔ V i = V j := by
  simp only [l1RealEqS2, holds2_s2AllNat, holds2_s2Iff, holds2, Function.update_self]
  exact Set.ext_iff.symm

/-- Test whether real slot `i` is the member-code set of the HF code in
natural slot 1. The universal natural slot 2 cannot capture slot 1. -/
def l1CodeEqS2 (i : ℕ) : S2Formula :=
  s2AllNat 2 (s2Iff (.mem 2 i) (.atom (bitF 2 1)))

lemma holds2_l1CodeEqS2 (v : ℕ → ℕ) (V : ℕ → Set ℕ) (i : ℕ) :
    holds2 v V (l1CodeEqS2 i) ↔ V i = codeHF (v 1) := by
  simp only [l1CodeEqS2, holds2_s2AllNat, holds2_s2Iff, holds2, bitF_iff,
    Function.update_self, Function.update_of_ne (show (1 : ℕ) ≠ 2 by decide)]
  exact Set.ext_iff.symm

/-- Code the left real as HF and test membership of that code in the right real. -/
def l1MemS2 (i j : ℕ) : S2Formula :=
  .someNat 1 (s2Both (l1CodeEqS2 i) (.mem 1 j))

lemma holds2_l1MemS2 (v : ℕ → ℕ) (V : ℕ → Set ℕ) (i j : ℕ) :
    holds2 v V (l1MemS2 i j) ↔ L1mem (V i) (V j) := by
  simp only [l1MemS2, holds2, holds2_s2Both, holds2_l1CodeEqS2, Function.update_self]
  exact (l1Mem_iff_exists_codeHF (V i) (V j)).symm

/-- Structural translation. The translated formula's truth is semantically
independent of the natural valuation `v`, as all natural indices read by
atomic macros are locally bound (or semantically invariant in `bitF`). -/
def l1ToS2 : L1Formula → S2Formula
  | .mem i j => l1MemS2 i j
  | .eq i j => l1RealEqS2 i j
  | .neg φ => .neg (l1ToS2 φ)
  | .disj φ ψ => .disj (l1ToS2 φ) (l1ToS2 ψ)
  | .some i φ => .someReal i (l1ToS2 φ)

/-- The real quantifier is the only constructor that needs both domain
inclusions. No condition on the free valuations is needed for this equivalence. -/
theorem holds2_l1ToS2 (hRaw : RawCodeEquivalence) (φ : L1Formula)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    holds2 v V (l1ToS2 φ) ↔ holdsL1 V φ := by
  induction φ generalizing V with
  | mem i j => exact holds2_l1MemS2 v V i j
  | eq i j => exact holds2_l1RealEqS2 v V i j
  | neg φ ih => exact not_congr (ih V)
  | disj φ ψ ihφ ihψ => exact or_congr (ihφ V) (ihψ V)
  | some i φ ih =>
      simp only [l1ToS2, holds2, holdsL1]
      constructor
      · rintro ⟨B, hB, hφ⟩
        exact ⟨B, hRaw hB, (ih (Function.update V i B)).mp hφ⟩
      · rintro ⟨B, hB, hφ⟩
        exact ⟨B, L1_subset_Sω1 hB, (ih (Function.update V i B)).mpr hφ⟩

/-- Read raw input from natural slot 0. Bind the ordinal's HF code in
natural slot 1, and bind its member-code set in real slot 0. -/
def l1InputToS2 (φ : L1Formula) : S2Formula :=
  .someNat 1 (s2Both (.atom (ordGraphAt 0 1))
    (.someReal 0 (s2Both (l1CodeEqS2 0) (l1ToS2 φ))))

lemma holds2_l1InputToS2 (hRaw : RawCodeEquivalence) (φ : L1Formula)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    holds2 v V (l1InputToS2 φ) ↔
      holdsL1 (Function.update V 0 (codeHF (ordinalCode (v 0)))) φ := by
  simp only [l1InputToS2, holds2, holds2_s2Both, ordGraphAt_iff, holds2_l1CodeEqS2,
    holds2_l1ToS2 hRaw, Function.update_self,
    Function.update_of_ne (show (0 : ℕ) ≠ 1 by decide)]
  constructor
  · rintro ⟨o, ho, B, _, hB, hφ⟩
    rw [hB, ho] at hφ
    exact hφ
  · intro hφ
    exact ⟨ordinalCode (v 0), rfl, codeHF (ordinalCode (v 0)),
      L1_subset_Sω1 (codeHF_mem_L1 _), rfl, hφ⟩

theorem actualSω2_subset_Sω2_of_rawCodeEquivalence (hRaw : RawCodeEquivalence) :
    actualSω2 ⊆ Sω2 := by
  intro A hA
  rcases hA with ⟨φ, V, hV, hφ⟩
  refine ⟨l1InputToS2 φ, V, fun i => L1_subset_Sω1 (hV i), fun n => ?_⟩
  exact (hφ n).trans (holds2_l1InputToS2 hRaw φ (fun _ => n) V).symm

theorem actualSω2_subset_Sω2 : actualSω2 ⊆ Sω2 :=
  actualSω2_subset_Sω2_of_rawCodeEquivalence Bridge.rawCodeEquivalence

end
end FVLT.PrimeBoundary.Hierarchy.Constructible
