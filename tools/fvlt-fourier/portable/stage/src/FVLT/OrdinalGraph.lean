import FVLT.PowerGraph
import FVLT.OrdinalCodes

/-! Arithmetization of the ordinal-code input conversion. -/
namespace FVLT.PrimeBoundary.Hierarchy.Constructible

open FVLT.PrimeBoundary.Hierarchy.Arith
open FVLT.PrimeBoundary.Hierarchy.Arith.PowerGraph
open Formula

set_option linter.style.haveILetI false

lemma ord_seq_iff (n y : ℕ) :
    (∃ a b, valAt a b 0 = 0 ∧ valAt a b n = y ∧
      ∀ i < n, valAt a b (i+1) = valAt a b i + 2 ^ (valAt a b i)) ↔
      y = ordinalCode n := by
  constructor
  · rintro ⟨a, b, h0, hn, step⟩
    have go (i : ℕ) (hi : i ≤ n) : valAt a b i = ordinalCode i := by
      induction i with
      | zero => simpa [ordinalCode] using h0
      | succ i ih =>
          rw [step i hi, ih (by omega), ordinalCode]
    exact hn.symm.trans (go n le_rfl)
  · rintro rfl
    let l := List.ofFn (fun i : Fin (n+1) => ordinalCode i.val)
    let z := (Nat.unbeta l).unpair
    have h (i : ℕ) (hi : i ≤ n) : valAt z.1 z.2 i = ordinalCode i := by
      have hl : i < l.length := by simp [l]; omega
      have e := Nat.beta_unbeta_coe l ⟨i, hl⟩
      change Nat.beta (Nat.unbeta l) i = l[i]'hl at e
      simpa only [Nat.beta, valAt, z, l, List.getElem_ofFn] using e
    refine ⟨z.1, z.2, by simpa [ordinalCode] using h 0 (Nat.zero_le n),
      h n le_rfl, fun i hi => ?_⟩
    rw [h (i+1) hi, h i hi.le, ordinalCode]

def ordBoundaryCells : Formula :=
  both (someNat 5 (both (numeral 5 0) (someNat 6 (both (numeral 6 0) cell))))
       (someNat 5 (both (equal 5 0) (someNat 6 (both (equal 6 1) cell))))

def ordIncrement : Formula :=
  someNat 4 (both (numeral 4 1)
    (someNat 16 (both (graphAt 6 16)
      (someNat 14 (both (plus 5 4 14)
        (someNat 15 (both (plus 6 16 15)
          (someNat 5 (both (equal 5 14)
            (someNat 6 (both (equal 6 15) cell)))))))))))

def ordSteps : Formula := allN 5
  (impl (someNat 7 (someNat 8 (someNat 9
    (both (numeral 7 1) (both (plus 5 7 8) (plus 8 9 0))))))
    (someNat 6 (both cell ordIncrement)))

def ordGraph : Formula := someNat 2 (someNat 3 (both ordBoundaryCells ordSteps))

lemma ordEnds_iff (v : ℕ → ℕ) : holds ordBoundaryCells v ↔
    valAt (v 2) (v 3) 0 = 0 ∧ valAt (v 2) (v 3) (v 0) = v 1 := by
  simp [ordBoundaryCells, both_iff, holds, cell_iff, Function.update, eq_comm]

lemma ordInc_iff (v : ℕ → ℕ) : holds ordIncrement v ↔
    v 6 + 2 ^ (v 6) = valAt (v 2) (v 3) (v 5+1) := by
  simp [ordIncrement, both_iff, holds, graphAt_iff, cell_iff, Function.update,
    eq_comm, add_comm]

lemma ordSteps_iff (v : ℕ → ℕ) : holds ordSteps v ↔
    ∀ i < v 0, valAt (v 2) (v 3) (i+1) =
      valAt (v 2) (v 3) i + 2 ^ (valAt (v 2) (v 3) i) := by
  simp [ordSteps, all_iff, impl_iff, both_iff, holds, cell_iff, ordInc_iff,
    Function.update]
  constructor
  · intro h i hi
    exact (h i (v 0 - (i+1)) (by omega)).symm
  · intro h i x hx
    exact (h i (by omega)).symm

lemma ordGraph_iff (v : ℕ → ℕ) : holds ordGraph v ↔ v 1 = ordinalCode (v 0) := by
  rw [← ord_seq_iff]
  simp [ordGraph, holds, both_iff, ordEnds_iff, ordSteps_iff, Function.update,
    and_assoc]

/-- Save both inputs before binding 0 and 1. -/
def ordGraphAt (i j : ℕ) : Formula :=
  let k := i+j+16
  let l := k+1
  someNat k (both (equal k i)
    (someNat l (both (equal l j)
      (someNat 0 (both (equal 0 k)
        (someNat 1 (both (equal 1 l) ordGraph)))))))

lemma ordGraphAt_iff (i j : ℕ) (v : ℕ → ℕ) :
    holds (ordGraphAt i j) v ↔ v j = ordinalCode (v i) := by
  let k := i+j+16
  let l := k+1
  have hi : i ≠ k := by unfold k; omega
  have hj : j ≠ k := by unfold k; omega
  have hl : j ≠ l := by unfold l k; omega
  have hk : k ≠ l := by unfold l; omega
  have hk0 : k ≠ 0 := by unfold k; omega
  have hl0 : l ≠ 0 := by unfold l; omega
  have hl1 : l ≠ 1 := by unfold l k; omega
  change holds (someNat k (both (equal k i)
    (someNat l (both (equal l j)
      (someNat 0 (both (equal 0 k)
        (someNat 1 (both (equal 1 l) ordGraph)))))))) v ↔ _
  simp [holds, both_iff, ordGraph_iff, Function.update, hi, hj, hl, hk, hk0,
    hl0, hl1]

/-- The graph of ordinal-code input conversion is arithmetical. -/
def OrdinalGraphArithmetic : Prop :=
  ∃ p : ℕ → ℕ → Formula, ∀ i j ρ, holds (p i j) ρ ↔ ρ j = ordinalCode (ρ i)

theorem ordinalGraphArithmetic : OrdinalGraphArithmetic :=
  ⟨ordGraphAt, ordGraphAt_iff⟩

end FVLT.PrimeBoundary.Hierarchy.Constructible