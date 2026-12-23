import GarciaRows
namespace Garcia.Crt
-- The simultaneous lift fixes class modulo 6 and cycles residues modulo 13.
theorem liftAction : ∀ i : Fin 78,
    (55*i.val%78)%6 = i.val%6 ∧ (55*i.val%78)%13 = 3*i.val%13 ∧
    55*(55*(55*i.val))%78 = i.val := by decide +kernel

theorem support (e : Nat) (h : mu e ≠ 0) : e%6 = 1 ∨ e%6 = 5 := by
  have h2 : e%2 ≠ 0 := by intro he; simp [mu,he] at h
  have h3 : e%3 ≠ 0 := by intro he; simp [mu,he] at h
  omega

abbrev Vec := Nat → Int
def add (p m : Vec) : Vec := fun i => p i + m i
def sub (p m : Vec) : Vec := fun i => p i - m i
def total5 (v : Vec) := v 0 + v 1 + v 2 + v 3 + v 4
def dot (p m : Vec) := p 0*m 0+p 1*m 1+p 2*m 2+p 3*m 3+p 4*m 4
def cross (v : Vec) := total5 v * total5 v - dot v v
def mixed (p m : Vec) := 2*(total5 p * total5 m - dot p m)
theorem splitCross (p m : Vec) :
    cross (add p m) = cross p + cross m + mixed p m ∧
    cross (sub p m) = cross p + cross m - mixed p m := by
  unfold cross mixed total5 dot add sub
  constructor <;> grind

def plus (s : List Entry) := part (s.filter fun a => a.1%6 == 1)
def minus (s : List Entry) := part (s.filter fun a => a.1%6 != 1)
theorem recombine (s : List Entry) : part s = add (plus s) (minus s) := by
  funext i
  unfold add plus minus part
  induction s with
  | nil => simp
  | cons a t ih => by_cases h : a.1%6 = 1 <;> simp [h,ih] <;> omega

def same (s : List Entry) := cross (plus s) + cross (minus s)
def mix (s : List Entry) := mixed (plus s) (minus s)
def twisted (s : List Entry) := cross (sub (plus s) (minus s))
theorem rowSplit (s : List Entry) :
    gap (s.map Prod.snd) - energy5 (contrast s) = same (contrast s) + mix (contrast s) := by
  rw [rowMass,parts]
  change cross (part (contrast s)) = _
  rw [recombine]
  exact (splitCross _ _).1

def sumRows (x : Nat) (f : List Entry → Int) :=
  ((indexed x).map fun s => f (contrast s)).sum
def A (x : Nat) := sumRows x same
def Bmix (x : Nat) := sumRows x mix
def T (x : Nat) := sumRows x twisted

def net (x : Nat) := sumRows x (fun s => cross (part s))
theorem accumulated (x : Nat) :
    net x = A x + Bmix x ∧ T x = A x - Bmix x := by
  unfold net A Bmix T sumRows
  generalize indexed x = rows'
  induction rows' with
  | nil => simp
  | cons s t ih =>
    simp only [List.map_cons,List.sum_cons]
    have h : cross (part (contrast s)) = same (contrast s) + mix (contrast s) := by
      rw [recombine]
      exact (splitCross _ _).1
    have g : twisted (contrast s) = same (contrast s) - mix (contrast s) :=
      (splitCross _ _).2
    rcases ih with ⟨u,v⟩
    rw [h,g,u,v]
    omega

theorem actualNet (x : Nat) : (G x : Int) - (V x : Int) = net x := by
  unfold G total V net sumRows
  rw [readRows,List.map_map]
  simp only [Function.comp_def]
  generalize indexed x = ss
  induction ss with
  | nil => simp
  | cons s t ih =>
    simp only [List.map_cons,List.sum_cons]
    have hp (l : List (List Entry)) :
        0 ≤ (l.map fun r => gap (r.map Prod.snd)).sum ∧
        0 ≤ (l.map fun r => energy5 (contrast r)).sum := by
      induction l with
      | nil => simp
      | cons r rs h =>
        simp only [List.map_cons,List.sum_cons]
        rw [rowMass r]
        refine ⟨Int.add_nonneg (sq _) h.1,Int.add_nonneg ?_ h.2⟩
        exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg
          (sq _) (sq _)) (sq _)) (sq _)) (sq _)
    have ht := hp t
    have hs := hp (s::t)
    simp only [List.map_cons,List.sum_cons] at hs
    have h : gap (s.map Prod.snd) - energy5 (contrast s) = cross (part (contrast s)) := by
      rw [rowMass,parts]
      rfl
    rw [Int.toNat_of_nonneg hs.1,Int.toNat_of_nonneg hs.2]
    rw [Int.toNat_of_nonneg ht.1,Int.toNat_of_nonneg ht.2] at ih
    rw [← ih, ← h]
    grind

#print axioms actualNet
theorem criterion (x : Nat) :
    net x * net x < A x * A x ↔ Bmix x * (2*A x+Bmix x) < 0 := by
  rw [(accumulated x).1]
  have h : (A x+Bmix x)*(A x+Bmix x) =
      A x*A x+Bmix x*(2*A x+Bmix x) := by grind
  omega

theorem twistCriterion (x : Nat) : net x ≤ 0 ↔ 2*A x ≤ T x := by
  have := accumulated x
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem actualSigns :
    A 60 = 8 ∧ Bmix 60 = -14 ∧ net 60 = -6 ∧
    A 80 = 10 ∧ Bmix 80 = 60 ∧ net 80 = 70 ∧
    A 120 = -24 ∧ Bmix 120 = 64 ∧ net 120 = 40 := by
  decide +kernel
#print axioms actualSigns
#print axioms accumulated
#print axioms criterion
#print axioms twistCriterion
#print axioms liftAction
#print axioms support
#print axioms rowSplit
end Garcia.Crt

