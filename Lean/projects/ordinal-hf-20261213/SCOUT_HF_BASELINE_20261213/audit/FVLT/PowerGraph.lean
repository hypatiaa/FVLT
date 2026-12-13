import FVLT.ArithmeticSelections
import Mathlib.Logic.Godel.GodelBetaFunction

/-! A graph formula with inputs 0 (exponent) and 1 (value). -/
namespace FVLT.PrimeBoundary.Hierarchy.Arith.PowerGraph
open Formula
def both (a b : Formula) := neg (disj (neg a) (neg b))
def allN (i : ℕ) (p : Formula) := neg (someNat i (neg p))
def impl (a b : Formula) := disj (neg a) b

theorem both_iff (a b : Formula) (v : ℕ → ℕ) :
    holds (both a b) v ↔ holds a v ∧ holds b v := by
  simp [both,holds]
theorem all_iff (i : ℕ) (p : Formula) (v : ℕ → ℕ) :
    holds (allN i p) v ↔ ∀ n, holds p (Function.update v i n) := by
  simp [allN,holds]
theorem impl_iff (a b : Formula) (v : ℕ → ℕ) :
    holds (impl a b) v ↔ (holds a v → holds b v) := by
  simp [impl,holds,imp_iff_not_or]

def valAt (a b i : ℕ) := a % ((i+1)*b+1)

/-- Slot 2 is the dividend, 3 the step, 4 the constant one, 5 the index,
6 the remainder. The local slots 7..13 encode the quotient and strict bound. -/
def readCell : Formula :=
  someNat 7 (both (plus 5 4 7)
   (someNat 8 (both (times 7 3 8)
    (someNat 9 (both (plus 8 4 9)
     (both (someNat 10 (someNat 11 (both (times 10 9 11) (plus 11 6 2))))
       (someNat 12 (someNat 13 (both (plus 6 4 12) (plus 12 13 9))))))))))

theorem rem_iff (a d y : ℕ) (hd : 0 < d) :
    ((∃ q, q*d+y=a) ∧ ∃ r, y+1+r=d) ↔ y = a%d := by
  constructor
  · rintro ⟨⟨q,rfl⟩,r,hr⟩
    rw [Nat.mul_comm q d, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : y < d)]
  · intro h
    subst y
    have lt := Nat.mod_lt a hd
    exact ⟨⟨a/d,by rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]⟩,⟨d-(a%d+1),by omega⟩⟩

set_option maxHeartbeats 800000 in
theorem read_iff (v : ℕ → ℕ) (one : v 4 = 1) :
    holds readCell v ↔ v 6 = valAt (v 2) (v 3) (v 5) := by
  simp [readCell,both_iff,holds,Function.update,one,valAt,← rem_iff _ _ _ (Nat.succ_pos _)]

theorem seq_iff (n y : ℕ) :
    (∃ a b, valAt a b 0 = 1 ∧ valAt a b n = y ∧
      ∀ i < n, valAt a b (i+1) = valAt a b i + valAt a b i) ↔ y = 2^n := by
  constructor
  · rintro ⟨a,b,h0,hn,step⟩
    have go (i) (hi : i ≤ n) : valAt a b i = 2^i := by
      induction i with
      | zero => simpa using h0
      | succ i ih => rw [step i hi,ih (by omega),pow_succ,Nat.mul_two]
    exact hn.symm.trans (go n le_rfl)
  · rintro rfl
    let l := List.ofFn (fun i : Fin (n+1) => (2:ℕ)^i.val)
    let z := (Nat.unbeta l).unpair
    have h (i : ℕ) (hi : i ≤ n) : valAt z.1 z.2 i = 2^i := by
      have hl : i < l.length := by simp [l]; omega
      have e := Nat.beta_unbeta_coe l ⟨i,hl⟩
      change Nat.beta (Nat.unbeta l) i = l[i]'hl at e
      simpa only [Nat.beta,valAt,z,l,List.getElem_ofFn] using e
    refine ⟨z.1,z.2,by simpa using h 0 (Nat.zero_le n),h n le_rfl,fun i hi => ?_⟩
    rw [h _ hi,h i hi.le,pow_succ,Nat.mul_two]

def cell : Formula := someNat 4 (both (numeral 4 1) readCell)

theorem cell_iff (v : ℕ → ℕ) : holds cell v ↔ v 6 = valAt (v 2) (v 3) (v 5) := by
  simp [cell,holds,both_iff,Function.update]
  rw [read_iff _ (by simp)]
  simp

def boundaryCells : Formula :=
  both (someNat 5 (both (numeral 5 0) (someNat 6 (both (numeral 6 1) cell))))
       (someNat 5 (both (equal 5 0) (someNat 6 (both (equal 6 1) cell))))

def increment : Formula :=
  someNat 4 (both (numeral 4 1)
    (someNat 14 (both (plus 5 4 14)
      (someNat 15 (both (plus 6 6 15)
        (someNat 5 (both (equal 5 14) (someNat 6 (both (equal 6 15) cell)))))))))

def steps : Formula := allN 5
  (impl (someNat 7 (someNat 8 (someNat 9
    (both (numeral 7 1) (both (plus 5 7 8) (plus 8 9 0))))))
    (someNat 6 (both cell increment)))

def graph : Formula := someNat 2 (someNat 3 (both boundaryCells steps))

theorem ends_iff (v : ℕ → ℕ) : holds boundaryCells v ↔
    valAt (v 2) (v 3) 0 = 1 ∧ valAt (v 2) (v 3) (v 0) = v 1 := by
  simp [boundaryCells,both_iff,holds,cell_iff,Function.update,eq_comm]

theorem inc_iff (v : ℕ → ℕ) : holds increment v ↔
    v 6 + v 6 = valAt (v 2) (v 3) (v 5+1) := by
  simp [increment,both_iff,holds,cell_iff,Function.update]

theorem steps_iff (v : ℕ → ℕ) : holds steps v ↔
    ∀ i < v 0, valAt (v 2) (v 3) (i+1) = valAt (v 2) (v 3) i + valAt (v 2) (v 3) i := by
  simp [steps,all_iff,impl_iff,both_iff,holds,cell_iff,inc_iff,Function.update]
  constructor
  · intro h i hi
    exact (h i (v 0 - (i+1)) (by omega)).symm
  · intro h i x hx
    exact (h i (by omega)).symm

theorem graph_iff (v : ℕ → ℕ) : holds graph v ↔ v 1 = 2 ^ v 0 := by
  rw [← seq_iff]
  simp [graph,holds,both_iff,ends_iff,steps_iff,Function.update,and_assoc]

theorem power_graph_exists : ∃ p : Formula, ∀ v : ℕ → ℕ, holds p v ↔ v 1 = 2 ^ v 0 :=
  ⟨graph, graph_iff⟩

/-- Save both inputs before binding 0 and 1. This also works for swapped or equal inputs. -/
def graphAt (i j : ℕ) : Formula :=
  let k := i+j+16
  let l := k+1
  someNat k (both (equal k i)
    (someNat l (both (equal l j)
      (someNat 0 (both (equal 0 k)
        (someNat 1 (both (equal 1 l) graph)))))))

theorem graphAt_iff (i j : ℕ) (v : ℕ → ℕ) :
    holds (graphAt i j) v ↔ v j = 2 ^ v i := by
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
        (someNat 1 (both (equal 1 l) graph)))))))) v ↔ _
  simp [holds,both_iff,graph_iff,Function.update,hi,hj,hl,hk,hk0,hl0,hl1]

end FVLT.PrimeBoundary.Hierarchy.Arith.PowerGraph
