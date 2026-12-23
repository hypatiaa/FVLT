import Compensation
namespace DirectTail
def hgt (x : Nat) := ((List.range (3*x+1)).filter fun a => a*a ≤ 3*x).length - 1
def ds (x : Nat) := (List.range (hgt x+1)).filter fun d => mu d != 0
def val (x d e : Nat) := mu d * mu e * K ((6*x/(d*e))%72)
def eligible (x d e : Nat) := decide (d < e) && decide (hgt x < d*e)
def row (x d : Nat) := ((ds x).filter (eligible x d)).map (val x d)
def headPart (x y d : Nat) :=
  ((((ds x).filter (eligible x d)).filter (fun e => decide (e < y))).map (val x d)).sum
def tailPart (x y d : Nat) :=
  ((((ds x).filter (eligible x d)).filter (fun e => !(decide (e < y)))).map (val x d)).sum
def size (x : Nat) (a : Nat → Int) := ((ds x).map fun d => a d*a d).sum
theorem split (x y d : Nat) : (row x d).sum = headPart x y d + tailPart x y d := by
  unfold row headPart tailPart
  generalize (ds x).filter (eligible x d) = l
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : a < y <;> simp [h,ih] <;> omega

theorem shortList (n y : Nat) (p : Nat → Bool) :
    (((List.range n).filter p).filter (fun e => decide (e < y))).length ≤ y := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : n < y
    · apply Nat.le_trans (List.length_filter_le _ _)
      apply Nat.le_trans (List.length_filter_le _ _)
      rw [List.length_range]; omega
    · rw [List.range_succ,List.filter_append,List.filter_append]
      rw [List.filter_filter] at ih
      cases hp : p n <;> simp [hp,h,ih]

theorem point (x y d : Nat) : headPart x y d * headPart x y d ≤ 25*(y:Int)*y := by
  let l := ((ds x).filter (eligible x d)).filter (fun e => decide (e < y))
  have hl : l.length ≤ y := by
    unfold l ds
    rw [List.filter_filter (p := eligible x d)]
    exact shortList _ _ _
  have hp (e : Nat) : val x d e ≤ 5 ∧ -5 ≤ val x d e := by
    have h : val x d e * val x d e ≤ 25 := termCap d e (6*x/(d*e))
    have := sq (val x d e - 6)
    have := sq (val x d e + 6)
    grind
  have u := sumCap l (val x d) 5 (fun e => (hp e).1)
  have v := sumCap l (fun e => -val x d e) 5 (fun e => by have := hp e; omega)
  have neg (s : List Nat) : (s.map fun e => -val x d e).sum = -(s.map (val x d)).sum := by
    induction s with
    | nil => simp
    | cons a t ih => simp only [List.map_cons,List.sum_cons]; omega
  rw [neg] at v
  change headPart x y d ≤ _ at u
  change -headPart x y d ≤ _ at v
  have z := Int.mul_nonneg (show 0 ≤ 5*(y:Int)-headPart x y d by omega)
    (show 0 ≤ 5*(y:Int)+headPart x y d by omega)
  grind

theorem headBound (x y : Nat) : size x (headPart x y) ≤ 25*(y:Int)^3 := by
  let f := fun d => headPart x y d * headPart x y d
  have trim (l : List Nat) :
      (l.map f).sum = ((l.filter fun d => decide (d<y)).map f).sum := by
    induction l with
    | nil => simp
    | cons d t ih =>
      by_cases h : d < y
      · simp [h,ih]
      · have z : headPart x y d = 0 := by
          unfold headPart
          rw [List.filter_filter]
          have empty (s : List Nat) :
              s.filter (fun e => decide (e < y) && eligible x d e) = [] := by
            induction s with
            | nil => rfl
            | cons a t it =>
              by_cases g : a < y
              · have : ¬d<a := by omega
                simp [eligible,this] at it ⊢
                exact it
              · simp [g,it]
          rw [empty]; rfl
        simp [h,ih,f,z]
  change ((ds x).map f).sum ≤ _
  rw [trim]
  apply Int.le_trans (sumCap _ f _ (point x y))
  have hl := shortList (hgt x+1) y (fun d => mu d != 0)
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hl)
    (show 0 ≤ 25*(y:Int)*y by grind))
  exact Int.le_of_eq (by grind)
def tailEnergy (y : Nat → Nat) (x : Nat) := (size x (tailPart x (y x))).toNat

theorem compare (x y : Nat) :
    B x + total energy x ≤ 2*size x (tailPart x y)+2*size x (headPart x y) ∧
    size x (tailPart x y) ≤ 2*(B x+total energy x)+2*size x (headPart x y) := by
  have aux (l : List Nat) :
      let b := (l.map fun d => raw (row x d)).sum
      let q := (l.map fun d => energy (row x d)).sum
      let t := (l.map fun d => tailPart x y d * tailPart x y d).sum
      let a := (l.map fun d => headPart x y d * headPart x y d).sum
      b+q ≤ 2*t+2*a ∧ t ≤ 2*(b+q)+2*a := by
    induction l with
    | nil => simp
    | cons d l ih =>
      simp only [List.map_cons,List.sum_cons] at *
      have hd : raw (row x d) + energy (row x d) =
          (headPart x y d+tailPart x y d)*(headPart x y d+tailPart x y d) := by
        unfold raw energy
        rw [split x y d]
        omega
      have := sq (headPart x y d-tailPart x y d)
      have := sq (2*headPart x y d+tailPart x y d)
      grind
  rw [actual]
  unfold total rows
  simp only [List.map_map,Function.comp_def]
  exact aux (ds x)

theorem linear (a : Nat) : Uniform (fun x => a*x) := by
  intro k hk
  refine ⟨a^k,?_⟩
  intro x hx
  rw [Nat.mul_pow,Nat.pow_succ x]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hx)

theorem reduction (y : Nat → Nat) (hy : ∀ x, y x ^ 3 ≤ x) :
    Uniform T ↔ Uniform (tailEnergy y) := by
  have hh (x : Nat) : size x (headPart x (y x)) ≤ 25*(x:Int) := by
    have h : (y x:Int)^3 ≤ x := by exact_mod_cast hy x
    have := headBound x (y x)
    omega
  constructor
  · intro h
    apply down _ (addUniform (addUniform h h) (linear 200))
    intro x
    have := (compare x (y x)).2
    have := hh x
    have := energyBound x
    unfold T tailEnergy
    omega
  · intro h
    apply down _ (addUniform (addUniform h h) (linear 50))
    intro x
    have := (compare x (y x)).1
    have := hh x
    have hn : 0 ≤ total energy x := by
      unfold total
      induction rows x with
      | nil => simp
      | cons a t ih => exact Int.add_nonneg (energyPos a) ih
    unfold T tailEnergy
    omega
#print axioms headBound
#print axioms reduction
end DirectTail

