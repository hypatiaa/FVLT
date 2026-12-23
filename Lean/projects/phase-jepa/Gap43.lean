import Phase
namespace Phase
def activeLoss (v : List Int) :=
  if 0 < B v then ((halves v).1 - (halves v).2) * ((halves v).1 - (halves v).2) else 0
def inactiveLoss (v : List Int) := if 0 < B v then 0 else P v

theorem rowLoss (v : List Int) :
    P v = pos (B v) + activeLoss v + inactiveLoss v := by
  by_cases hb : 0 < B v
  · have big : 2 ≤ v.length := by
      match v with
      | [] => simp [B,energy] at hb
      | [a] => simp [B,energy] at hb
      | a::b::cs => simp
    have hs : (halves v).1 + (halves v).2 = v.sum := by
      simp only [halves, ite_eq_right (by omega : ¬ v.length < 2)]
      rw [← List.sum_append, List.take_append_drop]
    have e := slack (halves v).1 (halves v).2
    rw [hs] at e
    have nn := sq ((halves v).1 - (halves v).2)
    simp only [activeLoss, inactiveLoss, ite_eq_left hb, P, pred, pos]
    unfold B at *
    omega
  · simp only [activeLoss, inactiveLoss, ite_eq_right hb, pos]
    omega

theorem totalLoss (rs : List (List Int)) :
    total P rs = total (fun v => pos (B v)) rs + total activeLoss rs + total inactiveLoss rs := by
  induction rs with
  | nil => simp [total]
  | cons v vs ih =>
    have h := rowLoss v
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    omega

#print axioms rowLoss
#print axioms totalLoss
-- Independent replay of the clipping identity proposed by Ergo.
theorem clipped (l r q : Int) :
    pred l r q = pos ((l+r)*(l+r)-q) + min (pred l r q) ((l-r)*(l-r)) := by
  have h := slack l r
  have h' := sq (l-r)
  unfold pred pos
  omega

-- Even just knowing that the halves oppose gives a cheaper bound.
def signBound (l r q : Int) :=
  if l*r ≤ 0 then pos (l*l+r*r-q) else pred l r q
theorem signSandwich (l r q : Int) :
    pos ((l+r)*(l+r)-q) ≤ signBound l r q ∧ signBound l r q ≤ pred l r q := by
  have h := bound l r q
  have hl := sq l
  have hr := sq r
  have h1 : (l+r)*(l+r) = l*l + r*r + 2*(l*r) := by grind
  have h2 : 2*l*l+2*r*r = 2*(l*l+r*r) := by grind
  unfold signBound
  split
  · unfold pred pos
    omega
  · exact ⟨h, Int.le_refl _⟩
#print axioms clipped
#print axioms signSandwich
end Phase

