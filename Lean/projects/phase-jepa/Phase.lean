import Init
namespace Phase
theorem sq (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have t := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    rw [Int.neg_mul_neg] at t
    exact t
def energy (xs : List Int) := (xs.map (fun z => z*z)).sum
def pos (t : Int) := max t 0
def pred (a b q : Int) := pos (2*a*a + 2*b*b - q)
theorem slack (a b : Int) :
    2*a*a+2*b*b-(a+b)*(a+b) = (a-b)*(a-b) := by grind
theorem bound (a b q : Int) :
    pos ((a+b)*(a+b)-q) ≤ pred a b q := by
  have id := slack a b
  have := sq (a-b)
  unfold pred pos
  omega
theorem dropped_factor :
    pos ((1+1)*(1+1)-2) > pos (2*1*1+1*1-2) := by decide
theorem energy_nn (v : List Int) : 0 ≤ energy v := by
  induction v with
  | nil => simp [energy]
  | cons z zs ih =>
    have e : energy (z::zs) = z*z+energy zs := by simp [energy]
    have := sq z
    omega
def halves (v : List Int) : Int × Int :=
  if v.length < 2 then (0,0) else
  ((v.take (v.length/2)).sum,(v.drop (v.length/2)).sum)
def P (v : List Int) := pred (halves v).1 (halves v).2 (energy v)
def M (v : List Int) := (halves v).1*(halves v).1 + (halves v).2*(halves v).2
def B (v : List Int) := v.sum*v.sum-energy v
theorem split_row (v : List Int) : pos (B v) ≤ P v := by
  by_cases small : v.length < 2
  · cases v with
    | nil => decide
    | cons z zs =>
      cases zs with
      | nil => simp [pos,B,P,pred,halves,energy]; omega
      | cons y ys => simp at small; omega
  · have t : (halves v).1+(halves v).2 = v.sum := by
      simp only [halves,ite_eq_right small]
      rw [← List.sum_append, List.take_append_drop]
    unfold B P
    rw [← t]
    apply bound
theorem sandwich (v : List Int) :
    P v ≤ 2*M v ∧ 2*M v ≤ P v + energy v := by
  have e := energy_nn v
  have ha := sq (halves v).1
  have hb := sq (halves v).2
  unfold P pred M pos
  rw [Int.mul_assoc, Int.mul_assoc 2 (halves v).2]
  omega
def total (f : List Int → Int) (rows : List (List Int)) := (rows.map f).sum
theorem aggregate (rs : List (List Int)) :
    total B rs ≤ total (fun v => pos (B v)) rs ∧
    total (fun v => pos (B v)) rs ≤ total P rs ∧
    total P rs ≤ 2*total M rs ∧
    2*total M rs ≤ total P rs + total energy rs := by
  induction rs with
  | nil => simp [total]
  | cons v vs ih =>
    have a : B v ≤ pos (B v) := by unfold pos; omega
    have b := split_row v
    have c := sandwich v
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    omega
#print axioms slack
#print axioms bound
#print axioms dropped_factor
#print axioms split_row
#print axioms sandwich
#print axioms aggregate
end Phase
