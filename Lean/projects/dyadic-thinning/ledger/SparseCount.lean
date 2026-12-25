import VernierTransfer
open Finset
namespace SparseCount
def val (h j : ℕ) := 6*(h/12+1+j)+1
def sieve : List ℕ := [5,7,11,13,17,19,23,29,31,37,41]
def bad (h L p : ℕ) := (range L).filter fun j => p ∣ val h j
theorem one (h L p : ℕ) (hp : 0 < p) (co : p.Coprime 6) :
    (bad h L p).card ≤ L/p+1 := by
  have sep (i j : ℕ) (hi : i ∈ bad h L p) (hj : j ∈ bad h L p)
      (le : i ≤ j) (eq : i/p = j/p) : j ≤ i := by
    have d : p ∣ 6*(j-i) := by
      rw [show 6*(j-i) = val h j - val h i by unfold val;omega]
      exact Nat.dvd_sub (mem_filter.mp hj).2 (mem_filter.mp hi).2
    have e := co.dvd_of_dvd_mul_left d
    have x := Nat.mod_add_div i p
    have y := Nat.mod_add_div j p
    rw [eq] at x
    have m := Nat.mod_lt j hp
    by_contra! g
    have := Nat.le_of_dvd (show 0 < j-i by omega) e
    omega
  rw [← card_range (L/p+1)]
  apply card_le_card_of_injOn (fun i => i/p)
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hi).1).le))
  · intro i hi j hj e
    change i/p = j/p at e
    rcases le_total i j with l|l
    · exact le_antisymm l (sep i j hi hj l e)
    · exact le_antisymm (sep j i hj hi l e.symm) l

def clean (h L : ℕ) (s : List ℕ) := (range L).filter fun j => ∀ p ∈ s, ¬ p ∣ val h j
theorem unionBound (h L : ℕ) (s : List ℕ) (ok : ∀ p ∈ s, 0 < p ∧ p.Coprime 6) :
    L ≤ (clean h L s).card + (s.map (fun p => L/p+1)).sum := by
  induction s with
  | nil => simp [clean]
  | cons p s ih =>
    have prev := ih (by intro k hk; exact ok k (by simp [hk]))
    obtain ⟨hp,co⟩ := ok p (by simp)
    have sub : clean h L s ⊆ clean h L (p::s) ∪ bad h L p := by
      intro i hi
      obtain ⟨a,b⟩ := mem_filter.mp hi
      by_cases d : p ∣ val h i
      · exact mem_union_right _ (mem_filter.mpr ⟨a,d⟩)
      apply mem_union_left
      exact mem_filter.mpr ⟨a,by simpa using And.intro d b⟩
    have z := (card_le_card sub).trans (card_union_le _ _)
    have w := one h L p hp co
    simp only [List.map_cons,List.sum_cons]
    omega
#print axioms one
#print axioms unionBound
end SparseCount
