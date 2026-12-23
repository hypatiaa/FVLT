import ReflectedBudget
open Reflected DirectTail LiftVernier
namespace HeightBand
def upper (x d : Nat) := decide (2*x < d*d)
def tailMu (x d : Nat) := (((ds x).filter (fun e => decide (d < e))).map mu).sum
theorem good (n x : Nat) (hn : n ∈ ds x) : mu n = 1 ∨ mu n = -1 := by
  have h := (List.mem_filter.mp hn).2
  exact (_root_.weight n).resolve_left (by simpa using h)
theorem zone (x d e : Nat) (hx : 2 ≤ x) (hd : 2*x < d*d)
    (he : e ∈ ds x) (lt : d < e) :
    hgt x < d*e ∧ clock x d e = 2 := by
  have h : hgt x * hgt x ≤ 3*x := height _ _
  have le : e ≤ hgt x := Nat.le_of_lt_succ (List.mem_range.mp (List.mem_filter.mp he).1)
  have low := Nat.mul_le_mul_left d (Nat.le_of_lt lt)
  have high := Nat.le_trans (Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt lt) le) le) h
  have t : hgt x ≤ 2*x := by
    apply Classical.byContradiction
    intro hbad
    have z := Nat.mul_le_mul (show 2 ≤ hgt x by omega) (show 2*x ≤ hgt x by omega)
    omega
  refine ⟨by omega,?_⟩
  have eq : 6*x/(d*e) = 2 := by
    have a := (Nat.le_div_iff_mul_le (show 0 < d*e by omega)).mpr (show 2*(d*e) ≤ 6*x by omega)
    have b := (Nat.div_lt_iff_lt_mul (show 0 < d*e by omega)).mpr (show 6*x < 3*(d*e) by omega)
    omega
  unfold clock; rw [eq]
theorem single (x d : Nat) (hx : 2 ≤ x) (hd : 2*x < d*d) (mem : d ∈ ds x) :
    cost (phases x d) = tailMu x d * tailMu x d := by
  have form (l : List Nat) (hl : ∀ e ∈ l, e ∈ ds x) (i : Nat) (hi : i < 36) :
      diff ((l.filter (eligible x d)).map (foldQ x d)) i =
      if i = 2 then mu d * ((l.filter (fun e => decide (d < e))).map mu).sum else 0 := by
    induction l with
    | nil => simp [diff,counts]
    | cons e l ih =>
      have hm := hl e (by simp)
      specialize ih (fun j hj => hl j (by simp [hj]))
      unfold diff counts at ih ⊢
      by_cases lt : d < e
      · obtain ⟨z,k⟩ := zone x d e hx hd hm lt
        have a : eligible x d e = true := by simp [eligible,lt,z]
        simp only [List.filter_cons,a,decide_eq_true lt,ite_true,List.map_cons,List.sum_cons,Int.mul_add]
        have hp : mu d * mu e = 1 ∨ mu d * mu e = -1 := by
          rcases good d x mem with u|u <;> rcases good e x hm with v|v <;> simp [u,v]
        have hf : foldQ x d e = if mu d * mu e = -1 then 69 else 2 := by simp [foldQ,k]
        rw [hf]
        grind only
      · have a : eligible x d e = false := by simp [eligible,lt]
        simpa only [List.filter_cons,a,lt,decide_false,Bool.false_eq_true,ite_false] using ih
  have eq : (List.range 36).map (fun i => diff (phases x d) i * diff (phases x d) i) =
      (List.range 36).map (fun i => if i=2 then tailMu x d * tailMu x d else (0:Int)) := by
    apply List.map_congr_left
    intro i hi
    unfold phases
    rw [form (ds x) (fun _ h => h) i (List.mem_range.mp hi)]
    unfold tailMu
    rcases good d x mem with u|u <;> by_cases b : i=2 <;> simp [u,b,Int.neg_mul_neg]
  unfold cost; rw [eq]
  generalize tailMu x d * tailMu x d = n
  rw [show List.range 36 = 0::1::2::List.range' 3 33 by decide]
  simp only [List.map_cons,List.sum_cons]
  have h : (List.range' 3 33).map (fun i => if i=2 then n else (0:Int)) = (List.range' 3 33).map (fun _ => (0:Int)) := by
    apply List.map_congr_left
    intro i hi
    obtain ⟨j,_,hj⟩ := List.mem_range'.mp hi
    simp [show i ≠ 2 by omega]
  rw [h,show ((List.range' 3 33).map (fun _ => (0:Int))).sum = 0 by decide]
  simp
def band (x : Nat) := (((ds x).filter (upper x)).map fun d => tailMu x d * tailMu x d).sum.toNat
theorem lower (x : Nat) (hx : 2 ≤ x) : band x ≤ budget x := by
  have pos (s : List Nat) : 0 ≤ cost s := by
    unfold cost
    generalize List.range 36 = l
    induction l with
    | nil => simp
    | cons i t ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Int.add_nonneg (sq _) ih
  have aux (l : List Nat) (hl : ∀ d ∈ l, d ∈ ds x) :
      ((l.filter (upper x)).map fun d => tailMu x d * tailMu x d).sum ≤
      (l.map fun d => cost (phases x d)).sum := by
    induction l with
    | nil => simp
    | cons d t ih =>
      specialize ih (fun j hj => hl j (by simp [hj]))
      rw [List.filter_cons]
      split
      · rename_i h
        simp only [List.map_cons,List.sum_cons,single x d hx (of_decide_eq_true h) (hl d (by simp))]
        omega
      · simp only [List.map_cons,List.sum_cons]
        have := pos (phases x d)
        omega
  exact Int.toNat_le_toNat (aux (ds x) (fun i hi => hi))
#print axioms single
#print axioms lower
end HeightBand

