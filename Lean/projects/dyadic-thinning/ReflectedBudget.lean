import LiftVernier
import MeetTransport
namespace Reflected
open DirectTail LiftVernier
theorem mirror : ∀ q : Fin 72, K (71-q.val) = -K q.val := by decide +kernel
theorem gearsMirror : ∀ q : Fin 72,
    gears (71-q.val) = (7-q.val%8,8-q.val%9) := by decide +kernel

-- A negative orientation is carried to the opposite phase bin, with
-- positive unit mass. No row sum is needed to construct these bins.
def counts (s : List Nat) (i : Nat) : Int :=
  (s.map fun j => if j=i then (1:Int) else 0).sum
def diff (s : List Nat) (i : Nat) := counts s i - counts s (71-i)
def read (s : List Nat) := ((List.range 36).map fun i => K i * diff s i).sum
def cost (s : List Nat) := ((List.range 36).map fun i => diff s i * diff s i).sum
def delta (q i : Nat) : Int := (if q=i then 1 else 0) - (if q=71-i then 1 else 0)
set_option maxHeartbeats 2000000
theorem one : ∀ q : Fin 72,
    ((List.range 36).map fun i => K i * delta q.val i).sum = K q.val := by decide +kernel

theorem sumPlus {α : Type} (l : List α) (a b : α → Int) :
    (l.map fun i => a i + b i).sum = (l.map a).sum + (l.map b).sum := by
  induction l with
  | nil => simp
  | cons i t ih => simp only [List.map_cons,List.sum_cons,ih]; omega
theorem readAll (s : List Nat) (hs : ∀ q ∈ s, q < 72) :
    read s = (s.map K).sum := by
  induction s with
  | nil => decide +kernel
  | cons q s ih =>
    have h : (fun i => K i * diff (q::s) i) =
        fun i => K i * delta q i + K i * diff s i := by
      funext i
      rw [← Int.mul_add]
      unfold diff counts delta
      simp only [List.map_cons,List.sum_cons]
      congr 1
      omega
    have hq := one ⟨q,hs q (by simp)⟩
    unfold read at *
    rw [h,sumPlus,hq,ih (fun i hi => hs i (by simp [hi]))]
    rfl

theorem cs (l : List Nat) (a b : Nat → Int) :
    let p := (l.map fun i => a i*b i).sum
    let u := (l.map fun i => a i*a i).sum
    let v := (l.map fun i => b i*b i).sum
    p*p ≤ u*v := by
  induction l with
  | nil => simp
  | cons i t ih =>
    have aux (l' : List Nat) :
        0 ≤ a i*a i*(l'.map fun j => b j*b j).sum +
            b i*b i*(l'.map fun j => a j*a j).sum -
            2*a i*b i*(l'.map fun j => a j*b j).sum := by
      induction l' with
      | nil => simp
      | cons j u hu =>
        have := sq (a i*b j-b i*a j)
        simp only [List.map_cons,List.sum_cons]
        grind
    have := aux t
    simp only [List.map_cons,List.sum_cons] at *
    grind
theorem localBound (s : List Nat) : read s * read s ≤ 362 * cost s := by
  have h := cs (List.range 36) K (diff s)
  have z : ((List.range 36).map fun i => K i*K i).sum = 362 := by decide +kernel
  simp only [z] at h
  exact h
def foldQ (x d e : Nat) := if mu d * mu e = -1 then 71-clock x d e else clock x d e
def phases (x d : Nat) := ((ds x).filter (eligible x d)).map (foldQ x d)
theorem rowEq (x d : Nat) (hd : d ∈ ds x) : (row x d).sum = read (phases x d) := by
  rw [readAll _ (by
    intro i hi
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hi
    have h : clock x d e < 72 := Nat.mod_lt _ (by decide)
    unfold foldQ; split <;> omega)]
  unfold row phases
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  have good (n : Nat) (hn : n ∈ ds x) : mu n = 1 ∨ mu n = -1 := by
    have h := (List.mem_filter.mp hn).2
    have hz : mu n ≠ 0 := by simpa using h
    exact (_root_.weight n).resolve_left hz
  have m := mirror ⟨clock x d e,Nat.mod_lt _ (by decide)⟩
  change K (71-clock x d e) = -K (clock x d e) at m
  change mu d * mu e * K (clock x d e) = K (foldQ x d e)
  rcases good d hd with a|a <;> rcases good e (List.mem_filter.mp he).1 with b|b <;> simp [foldQ,a,b,m]
def budget (x : Nat) := ((ds x).map fun d => cost (phases x d)).sum.toNat
theorem cap (x : Nat) : T x ≤ 362*budget x := by
  have aux (l : List Nat) (hl : ∀ d ∈ l, d ∈ ds x) :
      (l.map fun d => raw (row x d)).sum ≤ 362*(l.map fun d => cost (phases x d)).sum := by
    induction l with
    | nil => simp
    | cons d t ih =>
      have h := ih (fun j hj => hl j (by simp [hj]))
      have z := localBound (phases x d)
      have q := energyPos (row x d)
      have hr : raw (row x d) = read (phases x d)*read (phases x d) - energy (row x d) := by
        unfold raw energy; rw [rowEq x d (hl d (by simp))]
      simp only [List.map_cons,List.sum_cons]
      omega
  have he : B x = ((ds x).map fun d => raw (row x d)).sum := by
    rw [actual]; unfold total rows; rw [List.map_map]; rfl
  have := aux (ds x) (fun i hi => hi)
  unfold T budget; rw [he]; omega
theorem unmatched (x : Nat) (r : ∀ d, MeetTransport.Residual x d) :
    MeetTransport.cost x r ≤ 362*budget x + 1275*x :=
  Nat.le_trans (MeetTransport.envelope x r).2 (Nat.add_le_add_right (cap x) _)
#print axioms unmatched
theorem force (r : ∀ x d, MeetTransport.Residual x d) (hu : Uniform budget) :
    Uniform (fun x => MeetTransport.cost x (r x)) := by
  apply (MeetTransport.exactGap r).mpr
  intro k hk
  obtain ⟨c,hc⟩ := hu k hk
  refine ⟨362^k*c,?_⟩
  intro x hx
  apply Nat.le_trans (Nat.pow_le_pow_left (cap x) k)
  rw [Nat.mul_pow,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (hc x hx)
#print axioms mirror
#print axioms gearsMirror
#print axioms rowEq
#print axioms cap
#print axioms force
end Reflected

