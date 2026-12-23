import PositiveProjection
namespace MeetTransport
-- Strictly increasing enumeration of the surviving endpoint support.
structure Side (h : Nat) where
  count : Nat
  atRank : Nat → Nat
  pos : ∀ i, i < count → 0 < atRank i
  cap : ∀ i, i < count → atRank i ≤ h
  inc : ∀ i j, i < j → j < count → atRank i < atRank j
  units : Nat
  small : units ≤ 5*count

variable {h : Nat}
def cross (a b : Side h) := ∀ i j, i < a.count → j < b.count →
  a.atRank i ∣ b.atRank j ∨ b.atRank j ∣ a.atRank i

theorem rank (a : Side h) (i : Nat) (hi : i < a.count) : i+1 ≤ a.atRank i := by
  induction i with
  | zero => exact a.pos 0 hi
  | succ i ih =>
    have := ih (by omega)
    have := a.inc i (i+1) (by omega) hi
    omega

theorem spacing (a : Side h) (m u : Nat) (_hu : 0<u)
    (hd : ∀ i, m ≤ i → i < a.count → u ∣ a.atRank i) :
    (a.count-m)*u ≤ h := by
  have step (i : Nat) (hi : i < a.count) (hm : m ≤ i) :
      (i+1-m)*u ≤ a.atRank i := by
    induction i with
    | zero =>
      have := Nat.le_of_dvd (a.pos 0 hi) (hd 0 hm hi)
      rw [show 0+1-m=1 by omega,Nat.one_mul]
      assumption
    | succ i ih =>
      by_cases eq : m = i+1
      · rw [show i+1+1-m=1 by omega,Nat.one_mul]
        exact Nat.le_of_dvd (a.pos _ hi) (hd _ hm hi)
      have lt := a.inc i (i+1) (by omega) hi
      have dv : u ∣ a.atRank (i+1)-a.atRank i :=
        Nat.dvd_sub (hd _ hm hi) (hd _ (by omega) (by omega))
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) dv
      have := ih (by omega) (by omega)
      rw [show i+1+1-m=i+1-m+1 by omega,Nat.succ_mul]
      omega
  by_cases ht : m < a.count
  · have := step (a.count-1) (by omega) (by omega)
    rw [show a.count-1+1=a.count by omega] at this
    exact Nat.le_trans this (a.cap _ (by omega))
  · rw [Nat.sub_eq_zero_of_le (by omega : a.count ≤ m), Nat.zero_mul]
    omega

theorem ordered (a b : Side h) (hc : cross a b) (ha : 0<a.count)
    (hb : 0<b.count) (ho : a.atRank (a.count/2) ≤ b.atRank (b.count/2)) :
    a.count*b.count ≤ 4*h := by
  let u := a.atRank (a.count/2)
  have hr := rank a (a.count/2) (by omega)
  have step := spacing b (b.count/2) u (a.pos _ (by omega)) (by
    intro i hi hi'
    have le : u ≤ b.atRank i := by
      by_cases e : i=b.count/2
      · rw [e]; exact ho
      exact Nat.le_trans ho (Nat.le_of_lt (b.inc _ _ (by omega) hi'))
    rcases hc (a.count/2) i (by omega) hi' with p|p
    · exact p
    · have hle : b.atRank i ≤ u := Nat.le_of_dvd (a.pos _ (by omega)) p
      rw [Nat.le_antisymm le hle]
      exact Nat.dvd_refl _)
  have hu : a.count ≤ 2*u := by unfold u; omega
  have bound := Nat.mul_le_mul hu (show b.count ≤ 2*(b.count-b.count/2) by omega)
  apply Nat.le_trans bound
  rw [show 2*u*(2*(b.count-b.count/2)) = 4*((b.count-b.count/2)*u) by grind]
  exact Nat.mul_le_mul_left _ step

theorem product (a b : Side h) (hc : cross a b) : a.units*b.units ≤ 100*h := by
  have k : a.count*b.count ≤ 4*h := by
    by_cases ha : a.count=0
    · simp [ha]
    by_cases hb : b.count=0
    · simp [hb]
    cases Nat.le_total (a.atRank (a.count/2)) (b.atRank (b.count/2)) with
    | inl h1 => exact ordered a b hc (by omega) (by omega) h1
    | inr h1 =>
      rw [Nat.mul_comm]
      exact ordered b a (fun i j hi hj => (hc j i hj hi).symm) (by omega) (by omega) h1
  apply Nat.le_trans (Nat.mul_le_mul a.small b.small)
  rw [show 5*a.count*(5*b.count)=25*(a.count*b.count) by grind]
  omega
open DirectTail
-- Per-row conditions for any maximal split into opposite units.
structure Residual (x d : Nat) where
  p : Side (hgt x)
  n : Side (hgt x)
  maximal : cross p n
  balance : (row x d).sum = (p.units:Int) - n.units

def charge {x d} (r : Residual x d) : Int :=
  let u : Int := (r.p.units:Int) + r.n.units
  u*u
theorem localBound {x d} (r : Residual x d) :
    let s := (row x d).sum
    s*s ≤ charge r ∧ charge r ≤ s*s + 400*(hgt x:Int) := by
  have hp : (r.p.units:Int)*r.n.units ≤ 100*(hgt x:Int) := by
    exact_mod_cast product _ _ r.maximal
  have hn := Int.mul_nonneg (Int.natCast_nonneg r.p.units) (Int.natCast_nonneg r.n.units)
  unfold charge
  rw [r.balance]
  grind

def cost (x : Nat) (r : ∀ d, Residual x d) :=
  ((ds x).map fun d => charge (r d)).sum.toNat
theorem envelope (x : Nat) (r : ∀ d, Residual x d) :
    T x ≤ cost x r ∧ cost x r ≤ T x + 1275*x := by
  have aux (l : List Nat) :
      let w := (l.map fun d => raw (row x d)).sum + (l.map fun d => energy (row x d)).sum
      let b := (l.map fun d => charge (r d)).sum
      w ≤ b ∧ b ≤ w + (l.length:Int)*(400*(hgt x:Int)) := by
    induction l with
    | nil => simp
    | cons d l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one,
        Int.add_mul,Int.one_mul] at *
      have := localBound (r d)
      unfold raw energy at *
      omega
  have hd : (ds x).length ≤ hgt x := by
    have bound (n : Nat) : ((List.range (n+1)).filter fun d => mu d != 0).length ≤ n := by
      induction n with
      | zero => decide
      | succ n ih =>
        rw [List.range_succ,List.filter_append,List.length_append]
        have := List.length_filter_le (fun d => mu d != 0) [n+1]
        simp only [List.length_cons,List.length_nil] at this
        omega
    exact bound _
  have he : (ds x).length * hgt x ≤ 3*x :=
    Nat.le_trans (Nat.mul_le_mul_right _ hd) (height _ _)
  have cap : ((ds x).length:Int)*(400*(hgt x:Int)) ≤ 1200*(x:Int) := by
    rw [Int.mul_left_comm,← Int.natCast_mul]
    omega
  have eq (f : List Int → Int) : total f x = ((ds x).map fun d => f (row x d)).sum := by
    unfold total rows
    rw [List.map_map]
    rfl
  have hpos : 0 ≤ total energy x := by
    unfold total
    induction rows x with
    | nil => simp
    | cons a t ih => exact Int.add_nonneg (energyPos a) ih
  have hu := energyBound x
  rw [eq] at hpos hu
  have h := aux (ds x)
  unfold T cost
  rw [actual,eq]
  omega
theorem exactGap (r : ∀ x d, Residual x d) :
    Uniform (fun x => cost x (r x)) ↔ Uniform T :=
  ⟨fun hc => down (fun x => (envelope x (r x)).1) hc,
   fun ht => down (fun x => (envelope x (r x)).2) (addUniform ht (linear 1275))⟩
-- In the upper interval, even virtual joins must leave the height.
theorem escapes (e f j : Nat) (fe : ¬ f ∣ e) (ej : e ∣ j) (fj : f ∣ j)
    (nj : j ≠ 0) (rough : ∀ k, k ∣ j → 1 < k → 5 ≤ k)
    (high : h < 5*e) : h < j := by
  obtain ⟨k,rfl⟩ := ej
  have a : k ≠ 0 := by intro hk; simp [hk] at nj
  have b : k ≠ 1 := by intro hk; simp [hk,fe] at fj
  have t := rough k (Nat.dvd_mul_left k e) (by omega)
  have u := Nat.mul_le_mul_left e t
  omega
#print axioms escapes
#print axioms product
#print axioms envelope
#print axioms exactGap
end MeetTransport

