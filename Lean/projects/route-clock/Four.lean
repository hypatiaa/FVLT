import RouteWitness
namespace RouteWitness
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
def ps := [2,3,5,7,11,13]
def good (xs : List Nat) := ∀ p ∈ xs, p ∈ ps

theorem pos (p : Nat) (hp : p ∈ ps) : 0 < p := by
  simp [ps] at hp
  omega

def depth : Nat → Nat → Bool
  | 0, n => n == 1
  | k+1, n => n != 1 && ps.all (fun p => n%p != 0 || depth k (n/p))

theorem depth_ok (xs : List Nat) (g : good xs) (k : Nat)
    (h : depth k xs.prod = true) : xs.length = k := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons p s =>
      have hp := g p (by simp)
      simp [ps] at hp
      simp [depth] at h
      rcases hp with h'|h'|h'|h'|h'|h' <;> subst p <;> omega
  | succ k ih =>
    cases xs with
    | nil => simp [depth] at h
    | cons p s =>
      have hp := g p (by simp)
      have hpos := pos p hp
      simp only [depth, Bool.and_eq_true, List.all_eq_true] at h
      have e := h.2 p hp
      simp [Nat.mul_div_cancel_left _ hpos] at e
      exact congrArg Nat.succ (ih s (fun q hq => g q (by simp [hq])) e)



def ratio (p q r s : Nat) := (1+p)*(r*s) == (1+r)*(p*q)
theorem unique_table :
    ps.all (fun p => ps.all (fun q => ps.all (fun r => ps.all (fun s =>
      !ratio p q r s || (p == r && q == s))))) = true := by decide +kernel

theorem strip {x y p q r s : Nat} (hx : 0 < x)
    (hp : p ∈ ps) (hq : q ∈ ps) (hr : r ∈ ps) (hs : s ∈ ps)
    (e : x * (p*q) = y * (r*s)) (d : x + x*p = y + y*r) :
    p = r ∧ q = s ∧ x = y := by
  have l : x * (1+p) = y * (1+r) := by simpa [Nat.mul_add] using d
  have cross : (1+p)*(r*s) = (1+r)*(p*q) := by
    apply Nat.mul_left_cancel hx
    calc
      _ = x*(1+p)*(r*s) := by ac_rfl
      _ = (1+r)*(y*(r*s)) := by rw [l]; ac_rfl
      _ = _ := by rw [← e]; ac_rfl
  have table := unique_table
  simp only [List.all_eq_true] at table
  have eq := table p hp q hq r hr s hs
  simp [ratio,cross] at eq
  rw [eq.1] at l
  exact ⟨eq.1,eq.2,Nat.mul_right_cancel (by omega) l⟩

theorem clock_append (a b : List Nat) (x : Nat) :
    clock x (a ++ b) = clock x a + clock (x*a.prod) b := by
  induction a generalizing x with
  | nil => simp [clock]
  | cons p a ih => simp [clock,ih,Nat.mul_assoc,Nat.add_assoc]

theorem last_two (xs : List Nat) (m : Nat) (h : xs.length = m+2) :
    ∃ a p q, xs = a ++ [p,q] ∧ a.length = m := by
  have e : (xs.drop m).length = 2 := by rw [List.length_drop,h]; omega
  have f := List.take_append_drop m xs
  have g : (xs.take m).length = m := by simp [h]
  generalize xs.drop m = ys at e f
  match ys with
  | [p,q] => exact ⟨_,p,q,f.symm,g⟩
  | [] | [_] | _::_::_::_ => simp at e

theorem recover (k : Nat) (a b : List Nat) (ga : good a) (gb : good b)
    (ha : a.length = 2*k) (hb : b.length = 2*k)
    (ep : a.prod = b.prod) (hp : 0 < a.prod)
    (obs : ∀ i ≤ k, clock 1 (a.take (2*i)) = clock 1 (b.take (2*i))) : a = b := by
  induction k generalizing a b with
  | zero => simp at ha hb; rw [ha,hb]
  | succ k ih =>
    obtain ⟨x,p,q,rfl,hx⟩ := last_two a (2*k) (by omega)
    obtain ⟨y,r,s,rfl,hy⟩ := last_two b (2*k) (by omega)
    have pre (i : Nat) (hi : i ≤ k) := obs i (by omega)
    have smaller : ∀ i ≤ k, clock 1 (x.take (2*i)) = clock 1 (y.take (2*i)) := by
      intro i hi
      simpa only [List.take_append_of_le_length (show 2*i ≤ x.length by omega),
        List.take_append_of_le_length (show 2*i ≤ y.length by omega)] using pre i hi
    have same := smaller k (by omega)
    rw [← hx, List.take_length, hx, ← hy, List.take_length] at same
    have endtime := obs (k+1) (by omega)
    rw [← ha,List.take_length,ha,← hb,List.take_length] at endtime
    simp [clock_append,clock,same] at endtime
    simp [List.prod_append] at ep hp
    have xp : 0 < x.prod := by
      by_cases z : x.prod = 0
      · simp [z] at hp
      · omega
    obtain ⟨rfl,rfl,e⟩ := strip xp (ga p (by simp)) (ga q (by simp))
      (gb r (by simp)) (gb s (by simp)) ep endtime
    have h := ih x y (fun z hz => ga z (by simp [hz])) (fun z hz => gb z (by simp [hz]))
      hx hy e xp smaller
    rw [h]

end RouteWitness

