import Compensation

namespace Garcia
abbrev Entry := Nat × Int
def orbit (i : Nat) : Nat :=
  if i = 0 then 0 else if i = 1 ∨ i = 3 ∨ i = 9 then 1
  else if i = 2 ∨ i = 6 ∨ i = 5 then 2
  else if i = 4 ∨ i = 12 ∨ i = 10 then 3 else 4

theorem partition13 : ∀ i j : Fin 13, orbit i.val = orbit j.val ↔
    j.val = i.val ∨ j.val = 3*i.val%13 ∨ j.val = 9*i.val%13 := by decide +kernel

def mass (s : List Entry) := (s.map Prod.snd).sum
def part (s : List Entry) (k : Nat) :=
  (s.map fun a => if orbit (a.1%13) = k then a.2 else 0).sum
def energy5 (s : List Entry) :=
  let f := part s
  f 0*f 0 + f 1*f 1 + f 2*f 2 + f 3*f 3 + f 4*f 4

theorem parts (s : List Entry) :
    mass s = part s 0 + part s 1 + part s 2 + part s 3 + part s 4 := by
  unfold mass part
  induction s with
  | nil => simp
  | cons a t ih =>
    have h : ∀ i : Fin 13, orbit i.val = 0 ∨ orbit i.val = 1 ∨
        orbit i.val = 2 ∨ orbit i.val = 3 ∨ orbit i.val = 4 := by decide
    have ha := h ⟨a.1%13,by omega⟩
    simp only [List.map_cons,List.sum_cons]
    rcases ha with h|h|h|h|h <;> simp [h] <;> omega

theorem five (a b c d e : Int) :
    (a+b+c+d+e)*(a+b+c+d+e) ≤ 5*(a*a+b*b+c*c+d*d+e*e) := by
  have h : 5*(a*a+b*b+c*c+d*d+e*e) - (a+b+c+d+e)*(a+b+c+d+e) =
      (a-b)*(a-b)+(a-c)*(a-c)+(a-d)*(a-d)+(a-e)*(a-e)+
      (b-c)*(b-c)+(b-d)*(b-d)+(b-e)*(b-e)+
      (c-d)*(c-d)+(c-e)*(c-e)+(d-e)*(d-e) := by grind
  have := sq (a-b)
  have := sq (a-c)
  have := sq (a-d)
  have := sq (a-e)
  have := sq (b-c)
  have := sq (b-d)
  have := sq (b-e)
  have := sq (c-d)
  have := sq (c-e)
  have := sq (d-e)
  omega

def contrast (s : List Entry) : List Entry :=
  let w := s.filter fun a => a.2 != 0
  let n := w.length/2
  if n = 0 then [] else
  w.take n ++ (w.drop n).map fun a => (a.1,-a.2)

theorem negSum (s : List Entry) :
    (s.map fun a => -a.2).sum = -(s.map Prod.snd).sum := by
  induction s with
  | nil => simp
  | cons a t ih => simp only [List.map_cons,List.sum_cons]; omega

theorem keep (s : List Entry) :
    (s.map Prod.snd).filter (· != 0) = (s.filter fun a => a.2 != 0).map Prod.snd := by
  induction s with
  | nil => rfl
  | cons a t ih => by_cases h : a.2 = 0 <;> simp [h,ih]

theorem cut (s : List Entry) (n : Nat) :
    (s.map Prod.snd).take n = (s.take n).map Prod.snd ∧
    (s.map Prod.snd).drop n = (s.drop n).map Prod.snd := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    cases s with
    | nil => simp
    | cons a t =>
      exact ⟨congrArg (List.cons a.2) (ih t).1,(ih t).2⟩

theorem rowMass (s : List Entry) :
    gap (s.map Prod.snd) = mass (contrast s) * mass (contrast s) := by
  unfold gap contrast mass
  rw [keep]
  simp only [List.length_map,(cut _ _).1,(cut _ _).2]
  split
  · simp
  · simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,negSum,Int.sub_eq_add_neg]

def indexed (x : Nat) :=
  let h := ((List.range (3*x+1)).filter fun a => a*a ≤ 3*x).length - 1
  let ds := (List.range (h+1)).filter fun d => mu d != 0
  ds.map fun d => (ds.filter fun e => d < e && h < d*e).map fun e =>
      (e,mu d * mu e * K ((6*x/(d*e))%72))

def V (x : Nat) := ((indexed x).map fun s => energy5 (contrast s)).sum.toNat

theorem readRows (x : Nat) : rows x = (indexed x).map (List.map Prod.snd) := by
  simp [rows,indexed,List.map_map,Function.comp_def]

theorem actualBound (x : Nat) : G x ≤ 5*V x := by
  have bound (ss : List (List Entry)) :
      (ss.map fun s => gap (s.map Prod.snd)).sum ≤
        5*(ss.map fun s => energy5 (contrast s)).sum := by
    induction ss with
    | nil => simp
    | cons s t ih =>
      have h : mass (contrast s) * mass (contrast s) ≤ 5 * energy5 (contrast s) := by
        rw [parts]
        exact five _ _ _ _ _
      simp only [List.map_cons,List.sum_cons]
      rw [rowMass]
      omega
  unfold G total V
  rw [readRows,List.map_map]
  simp only [Function.comp_def]
  exact toNatFive _ _ (bound (indexed x))
where
  toNatFive (a b : Int) (h : a ≤ 5*b) : a.toNat ≤ 5*b.toNat := by omega

theorem transferV (hv : Uniform V) : Uniform G := by
  intro k hk
  obtain ⟨c,hc⟩ := hv k hk
  refine ⟨5^k*c, ?_⟩
  intro x hx
  apply Nat.le_trans (Nat.pow_le_pow_left (actualBound x) k)
  rw [Nat.mul_pow,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (hc x hx)

#print axioms partition13
#print axioms rowMass
#print axioms actualBound
#print axioms transferV

-- Abstract profiles only. No assertion that these arise from indexed x.
def invariant (z : Nat → Int) := ∀ i : Fin 13, z (3*i.val%13) = z i.val
def twin (s : Int) (i : Nat) := if i = 0 then 0 else if orbit i ≤ 2 then 1 else s
def profile (z : Nat → Int) : List Entry := (List.range 13).map (fun i => (i,z i))

theorem twins : invariant (twin 1) ∧ invariant (twin (-1)) ∧
    energy5 (profile (twin 1)) = 36 ∧ energy5 (profile (twin (-1))) = 36 ∧
    mass (profile (twin 1)) = 12 ∧ mass (profile (twin (-1))) = 0 := by
  unfold invariant
  decide +kernel

theorem coherentMass (t : Nat) : invariant (fun _ => (t:Int)) ∧
    mass (profile (fun _ => (t:Int))) = 13*(t:Int) := by
  constructor
  · intro i
    rfl
  · simp [mass,profile,List.range_succ] <;> omega

-- t identical rows at scale x = t² violate the k = 3 budget.
theorem obstruction (c : Nat) : ∃ t : Nat, 0<t ∧ c * (t*t)^4 < (t*(13*t)^2)^3 := by
  let t := c+1
  refine ⟨t,by omega,?_⟩
  have h : c*(t*t)^4 < t*(t*t)^4 := Nat.mul_lt_mul_of_pos_right (by omega)
    (Nat.pow_pos (Nat.mul_pos (by omega) (by omega)))
  have he : t*(t*t)^4 = (t*(t*t))^3 := by grind
  rw [he] at h
  apply Nat.lt_of_lt_of_le h
  apply Nat.pow_le_pow_left
  apply Nat.mul_le_mul_left
  rw [Nat.pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

def residue (s : List Entry) (j : Nat) :=
  (s.map fun a => if a.1%13 = j then a.2 else 0).sum

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem actualBreak :
    let s := contrast ((indexed 80)[1]?.getD [])
    s = [(7,1),(11,5),(13,5)] ∧ residue s 7 = 1 ∧ residue s (3*7%13) = 0 := by
  decide +kernel

#print axioms actualBreak
#print axioms twins
#print axioms coherentMass
#print axioms obstruction
end Garcia

