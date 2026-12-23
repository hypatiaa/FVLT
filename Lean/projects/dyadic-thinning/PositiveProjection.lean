import DirectTail
namespace PositiveProjection
open DirectTail
-- Projection of a multiset of signed capacities. A flow may use only
-- permitted edges. No global signed total occurs in the constructors.
abbrev Token := Nat × Int
def projection (l : List Token) := (l.map Prod.snd).sum
def capacity (l : List Token) := (l.map fun t => t.2.natAbs).sum
inductive Flow (edge : Nat → Nat → Prop) : List Token → Nat → Prop
  | empty : Flow edge [] 0
  | leave {l n} (i : Nat) (w : Int) : Flow edge l n →
      Flow edge ((i,w)::l) (w.natAbs+n)
  | matchPair {l n i j} (w : Int) : edge i j → Flow edge l n →
      Flow edge ((i,w)::(j,-w)::l) n
  | reorder {l r n} : List.Perm l r → Flow edge l n → Flow edge r n
  | merge {l n i} (a b : Int) : a*b ≥ 0 →
      Flow edge ((i,a)::(i,b)::l) n → Flow edge ((i,a+b)::l) n

theorem permSum {l r : List Int} (h : List.Perm l r) : l.sum = r.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh
theorem contraction {edge l n} (p : Flow edge l n) : (projection l).natAbs ≤ n := by
  induction p with
  | empty => decide
  | leave i w _ ih => simp only [projection,List.map_cons,List.sum_cons] at *; omega
  | matchPair w _ _ ih => simp only [projection,List.map_cons,List.sum_cons] at *; omega
  | reorder h _ ih => unfold projection at *; rw [← permSum (h.map Prod.snd)]; exact ih
  | merge a b _ _ ih => simp only [projection,List.map_cons,List.sum_cons] at *; omega

def tokens (x y d : Nat) : List Token :=
  ((((ds x).filter (eligible x d)).filter (fun e => !(decide (e < y)))).map
    fun e => (e,val x d e))
def bill (x : Nat) (n : Nat → Nat) := ((ds x).map fun d => n d * n d).sum
theorem projectionBound (x y : Nat) (edge : Nat → Nat → Prop) (n : Nat → Nat)
    (cert : ∀ d, Flow edge (tokens x y d) (n d)) :
    (size x (tailPart x y)).toNat ≤ bill x n := by
  have hp (d : Nat) : (tailPart x y d).natAbs ≤ n d := by
    have h := contraction (cert d)
    simp only [projection,tokens,List.map_map,Function.comp_def] at h
    exact h
  unfold size bill
  generalize ds x = l
  induction l with
  | nil => simp
  | cons d l ih =>
    have hu := Nat.mul_le_mul (hp d) (hp d)
    rw [← Int.natAbs_mul] at hu
    simp only [List.map_cons,List.sum_cons]
    omega

theorem force (y : Nat → Nat) (hy : ∀ x, y x ^ 3 ≤ x)
    (edge : Nat → Nat → Prop) (n : Nat → Nat → Nat)
    (cert : ∀ x d, Flow edge (tokens x (y x) d) (n x d))
    (cost : Uniform (fun x => bill x (n x))) : Uniform T :=
  (reduction y hy).mpr (down (fun x => projectionBound x (y x) edge (n x) (cert x)) cost)

-- A prime step among filtered endpoints multiplies by at least five.
theorem noEdge (e f p h : Nat) (large : h < 5*e) (hp : 5 ≤ p)
    (hf : f ≤ h) : f ≠ p*e := by
  have := Nat.mul_le_mul_right e hp
  omega
def jump (e f : Nat) := 5*e ≤ f
theorem permNat {l r : List Nat} (h : List.Perm l r) : l.sum = r.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh
theorem stuck {l n} (h : Nat) (p : Flow jump l n)
    (inside : ∀ t ∈ l, h < 5*t.1 ∧ t.1 ≤ h) : capacity l ≤ n := by
  induction p with
  | empty => decide
  | leave i w _ ih =>
    have := ih (fun t ht => inside t (List.mem_cons_of_mem _ ht))
    simp only [capacity,List.map_cons,List.sum_cons] at *
    omega
  | @matchPair l n i j w hj _ ih =>
    have a := inside (i,w) (by simp)
    have b := inside (j,-w) (by simp)
    unfold jump at hj
    simp only at a b
    omega
  | reorder hp _ ih =>
    unfold capacity
    rw [← permNat (hp.map _)]
    exact ih (fun t ht => inside t (hp.mem_iff.mp ht))
  | @merge l n i a b hsign _ ih =>
    have z := inside (i,a+b) (by simp)
    have k := ih (by
      intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl|rfl|hm
      · exact z
      · exact z
      · exact inside _ (by simp [hm]))
    simp only [capacity,List.map_cons,List.sum_cons] at *
    grind

theorem plateau (h d e : Nat) (hd : 5*h < 6*d) (he : d < e)
    (cap : e ≤ h) : K ((2*h*h/(d*e))%72) = 1 := by
  have lo : 2*(d*e) ≤ 2*h*h := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) cap)
  have hi : 2*h*h < 3*(d*e) := by
    have a := Nat.mul_lt_mul_of_pos_right hd (show 0 < 5*h by omega)
    have b := Nat.mul_lt_mul_of_pos_left (show 5*h < 6*e by omega) (show 0 < 6*d by omega)
    grind
  have pos := Nat.mul_pos (show 0 < d by omega) (show 0 < e by omega)
  have u := (Nat.le_div_iff_mul_le pos).mpr lo
  have v := (Nat.div_lt_iff_lt_mul pos).mpr hi
  rw [show 2*h*h/(d*e) = 2 by omega]
  decide
-- Full upper triangular block: row capacity m-1, m-2, ..., 0.
def blockCost : Nat → Nat
  | 0 => 0
  | n+1 => blockCost n + n*n
theorem cubic (m : Nat) : 6*blockCost m + 3*m*m = 2*m*m*m + m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [blockCost]; grind
theorem costLower (m : Nat) : m^3 ≤ blockCost (2*m) := by
  have := cubic (2*m)
  by_cases hm : m = 0
  · subst m; decide
  have h := Nat.mul_le_mul_left (m*m) (show 1 ≤ m by omega)
  by_cases ho : m = 1
  · subst m; decide
  have g := Nat.mul_le_mul_left (m*m) (show 2 ≤ m by omega)
  grind
-- If a linear-size block is left untouched at quadratic scales,
-- k = 3 already contradicts the required growth bound.
theorem obstruction (f : Nat → Nat) (a : Nat) (ha : 0 < a)
    (hb : ∀ m : Nat, 0 < m → blockCost (2*m) ≤ f (a*m*m)) :
    ¬ Uniform f := by
  intro hu
  obtain ⟨c,hc⟩ := hu 3 (by decide)
  let m := c*a^4+1
  have hm : 0 < m := by omega
  have hz := hc (a*m*m) (Nat.mul_pos (Nat.mul_pos ha hm) hm)
  have hv := Nat.pow_le_pow_left (Nat.le_trans (costLower m) (hb m hm)) 3
  have ht := Nat.mul_lt_mul_of_pos_right (show c*a^4 < m by omega)
    (show 0 < m^8 from Nat.pow_pos hm)
  have he : c*a^4*m^8 = c*(a*m*m)^4 := by grind
  have hi : m*m^8 = (m^3)^3 := by grind
  rw [he,hi] at ht
  exact Nat.not_lt_of_le (Nat.le_trans hv hz) ht
#print axioms cubic
#print axioms obstruction
#print axioms stuck
#print axioms plateau
#print axioms force
#print axioms noEdge
end PositiveProjection

