
import HeightBand
import HeightAccepted
namespace HeightTransfer
open Reflected
noncomputable section
-- A finite common padding of the reflected vectors at any two cutoffs.
def coord (x d i : Nat) : Int :=
  if d ∈ DirectTail.ds x then diff (phases x d) i else 0
def slice (rows : List Nat) (f : Nat → Nat → Int) : Int :=
  (rows.map fun d => ((List.range 36).map (f d)).sum).sum
theorem nonneg (l : List Int) (h : ∀ i ∈ l, 0 ≤ i) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons i t ih =>
    rw [List.sum_cons]
    exact Int.add_nonneg (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))
theorem norm (x : Nat) :
    (budget x : Int) = slice (DirectTail.ds x) (fun d i => coord x d i * coord x d i) := by
  unfold budget slice
  have pos : 0 ≤ ((DirectTail.ds x).map fun d => cost (phases x d)).sum := by
    apply nonneg
    intro a ha
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp ha
    unfold cost
    apply nonneg
    intro b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    exact sq _
  rw [Int.toNat_of_nonneg pos]
  congr 1
  apply List.map_congr_left
  intro d hd
  simp [coord,hd,cost]
open DirectTail
def square (x : Nat) (d i : Nat) := coord x d i * coord x d i
theorem padded (x n : Nat) (hn : hgt x < n) :
    slice (List.range n) (square x) = (budget x:Int) := by
  rw [norm]
  have z (d : Nat) (hd : d ∉ ds x) :
      ((List.range 36).map (square x d)).sum = 0 := by
    rw [show square x d = fun _ => (0:Int) by funext i; simp [square,coord,hd]]
    decide
  have filt (l : List Nat) (hl : ∀ d ∈ l, d ∉ ds x) : slice l (square x) = 0 := by
    induction l with
    | nil => rfl
    | cons a t ih =>
      specialize ih (fun d hd => hl d (by simp [hd]))
      unfold slice at *
      rw [List.map_cons,List.sum_cons,z a (hl a (by simp)),ih]; rfl
  have small (l : List Nat) :
      slice l (square x) = slice (l.filter fun d => mu d != 0) (square x) := by
    induction l with
    | nil => rfl
    | cons a t ih =>
      unfold slice at *
      rw [List.filter_cons]
      split
      · rw [List.map_cons,List.sum_cons,ih]; rfl
      · rename_i h
        have ha : a ∉ ds x := fun hm => h (List.mem_filter.mp hm).2
        rw [List.map_cons,List.sum_cons,z a ha,Int.zero_add,ih]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  rw [hk,List.range_add]
  have a := filt ((List.range k).map fun j => (hgt x).succ + j) (by
    intro d hd hm
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hd
    have := List.mem_range.mp (List.mem_filter.mp hm).1
    omega)
  have b := small (List.range (hgt x+1))
  unfold slice at *
  rw [List.map_append,List.sum_append,a,Int.add_zero,b]
  rfl
theorem changeEnergy (x y n : Nat) (hx : hgt x < n) (hy : hgt y < n) :
    (budget y:Int) - budget x =
    slice (List.range n) (fun d i =>
      let a := coord x d i
      let b := coord y d i
      (b-a)*(b-a) + 2*a*(b-a)) := by
  rw [← padded x n hx,← padded y n hy]
  have sub (l : List Nat) (f g : Nat → Int) :
      (l.map f).sum - (l.map g).sum = (l.map fun i => f i - g i).sum := by
    induction l with
    | nil => rfl
    | cons i t ih => simp only [List.map_cons,List.sum_cons]; omega
  unfold slice
  rw [sub]
  apply congrArg List.sum
  apply List.map_congr_left
  intro d _
  rw [sub]
  simp only [square,heightDrift]
theorem necessary (h : Uniform budget) : Uniform HeightBand.band := by
  intro k hk
  obtain ⟨C,hC⟩ := h k hk
  refine ⟨C+HeightBand.band 1 ^ k,?_⟩
  intro x hx
  by_cases ht : 2 ≤ x
  · exact Nat.le_trans (Nat.pow_le_pow_left (HeightBand.lower x ht) k)
      (Nat.le_trans (hC x hx) (Nat.mul_le_mul_right _ (by omega)))
  · have : x = 1 := by omega
    subst x; simp
#print axioms norm
#print axioms changeEnergy


#print axioms necessary
end
end HeightTransfer


