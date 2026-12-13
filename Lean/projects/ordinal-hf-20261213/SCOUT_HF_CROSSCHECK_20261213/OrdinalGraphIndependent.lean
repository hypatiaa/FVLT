import FVLT.PowerGraph

/-! Independent reconstruction of the ordinal graph described by Ergo.
The separate namespace allows coexistence with Scout's FVLT.OrdinalGraph.
Use ordGraphAt_iff_of_sum to specialize directly to an external ordinalCode. -/
namespace FVLT.PrimeBoundary.Hierarchy.Arith.OrdinalGraphIndependent
open Formula
open PowerGraph (both both_iff impl impl_iff allN all_iff valAt cell cell_iff graphAt graphAt_iff)

def ordinalCode : ℕ → ℕ
  | 0 => 0
  | n+1 => ordinalCode n + 2 ^ ordinalCode n

theorem ordinalCode_sum (n : ℕ) :
    ordinalCode n = ∑ k ∈ Finset.range n, 2 ^ ordinalCode k := by
  induction n with
  | zero => simp [ordinalCode]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

theorem seq_iff (n y : ℕ) :
    (∃ a b, valAt a b 0 = 0 ∧ valAt a b n = y ∧
      ∀ i < n, valAt a b (i+1) = valAt a b i + 2 ^ valAt a b i) ↔ y = ordinalCode n := by
  constructor
  · rintro ⟨a,b,h0,hn,step⟩
    have go (i) (hi : i ≤ n) : valAt a b i = ordinalCode i := by
      induction i with
      | zero => exact h0
      | succ i ih => rw [step i hi,ih (by omega),ordinalCode]
    exact hn.symm.trans (go n le_rfl)
  · rintro rfl
    let l := List.ofFn (fun i : Fin (n+1) => ordinalCode i.val)
    let z := (Nat.unbeta l).unpair
    have h (i : ℕ) (hi : i ≤ n) : valAt z.1 z.2 i = ordinalCode i := by
      have hl : i < l.length := by simp [l]; omega
      have e := Nat.beta_unbeta_coe l ⟨i,hl⟩
      change Nat.beta (Nat.unbeta l) i = l[i]'hl at e
      simpa only [Nat.beta,valAt,z,l,List.getElem_ofFn] using e
    refine ⟨z.1,z.2,h 0 (Nat.zero_le n),h n le_rfl,fun i hi => ?_⟩
    rw [h _ hi,h i hi.le,ordinalCode]

def boundaryCells : Formula :=
  both (someNat 5 (both (numeral 5 0) (someNat 6 (both (numeral 6 0) cell))))
       (someNat 5 (both (equal 5 0) (someNat 6 (both (equal 6 1) cell))))

/-- Slot 16 stores the power. The inner power graph binds its own local variables. -/
def increment : Formula :=
  someNat 4 (both (numeral 4 1)
    (someNat 14 (both (plus 5 4 14)
      (someNat 16 (both (graphAt 6 16)
       (someNat 15 (both (plus 6 16 15)
        (someNat 5 (both (equal 5 14) (someNat 6 (both (equal 6 15) cell)))))))))))

def steps : Formula := allN 5
  (impl (someNat 7 (someNat 8 (someNat 9
    (both (numeral 7 1) (both (plus 5 7 8) (plus 8 9 0))))))
    (someNat 6 (both cell increment)))

def ordGraph : Formula := someNat 2 (someNat 3 (both boundaryCells steps))

theorem ends_iff (v : ℕ → ℕ) : holds boundaryCells v ↔
    valAt (v 2) (v 3) 0 = 0 ∧ valAt (v 2) (v 3) (v 0) = v 1 := by
  simp [boundaryCells,both_iff,holds,cell_iff,Function.update,eq_comm]

theorem inc_iff (v : ℕ → ℕ) : holds increment v ↔
    v 6 + 2 ^ v 6 = valAt (v 2) (v 3) (v 5+1) := by
  simp [increment,graphAt_iff,both_iff,holds,cell_iff,Function.update]

theorem steps_iff (v : ℕ → ℕ) : holds steps v ↔
    ∀ i < v 0, valAt (v 2) (v 3) (i+1) = valAt (v 2) (v 3) i + 2 ^ valAt (v 2) (v 3) i := by
  simp [steps,all_iff,impl_iff,both_iff,holds,cell_iff,inc_iff,Function.update]
  constructor
  · intro h i hi
    exact (h i (v 0 - (i+1)) (by omega)).symm
  · intro h i x hx
    exact (h i (by omega)).symm

theorem ordGraph_iff (v : ℕ → ℕ) : holds ordGraph v ↔ v 1 = ordinalCode (v 0) := by
  rw [← seq_iff]
  simp [ordGraph,holds,both_iff,ends_iff,steps_iff,Function.update,and_assoc]

/-- Save both inputs before binding 0 and 1. This also works for swapped or equal inputs. -/
def ordGraphAt (i j : ℕ) : Formula :=
  let k := i+j+16
  let l := k+1
  someNat k (both (equal k i)
    (someNat l (both (equal l j)
      (someNat 0 (both (equal 0 k)
        (someNat 1 (both (equal 1 l) ordGraph)))))))

theorem ordGraphAt_iff (i j : ℕ) (v : ℕ → ℕ) :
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
  simp [holds,both_iff,ordGraph_iff,Function.update,hi,hj,hl,hk,hk0,hl0,hl1]

def OrdinalGraphArithmetic : Prop :=
  ∃ p : ℕ → ℕ → Formula, ∀ i j (v : ℕ → ℕ), holds (p i j) v ↔ v j = ordinalCode (v i)

theorem ordinalGraphArithmetic : OrdinalGraphArithmetic :=
  ⟨ordGraphAt, ordGraphAt_iff⟩

/-- A bridge to any implementation satisfying the ordinal finite-sum law. -/
theorem ordGraphAt_iff_of_sum (c : ℕ → ℕ)
    (hc : ∀ n, c n = ∑ k ∈ Finset.range n, 2 ^ c k)
    (i j : ℕ) (v : ℕ → ℕ) :
    holds (ordGraphAt i j) v ↔ v j = c (v i) := by
  have agree (n : ℕ) : ordinalCode n = c n := by
    induction n with
    | zero => simpa [ordinalCode] using (hc 0).symm
    | succ n ih =>
      rw [hc (n+1), Finset.sum_range_succ, ← hc n, ← ih]
      rfl
  rw [ordGraphAt_iff, agree]

end FVLT.PrimeBoundary.Hierarchy.Arith.OrdinalGraphIndependent
