import Four
namespace RouteWitness
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

def routes : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, n => ps.flatMap fun p =>
    if n%p = 0 then (routes k (n/p)).map (p :: ·) else []

theorem covers (xs : List Nat) (g : good xs) :
    xs ∈ routes xs.length xs.prod := by
  induction xs with
  | nil => simp [routes]
  | cons p s ih =>
    have hp := g p (by simp)
    rw [List.length_cons,List.prod_cons,routes,List.mem_flatMap]
    refine ⟨p,hp,?_⟩
    rw [ite_eq_left (Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_mul_right _ _)),
      Nat.mul_div_cancel_left _ (pos p hp)]
    exact List.mem_map.mpr ⟨s,ih (fun z hz => g z (by simp [hz])),rfl⟩

def table (n k : Nat) := (routes k n).map (fun xs => (clock 1 xs,xs))
def decode (n k t : Nat) := (table n k).lookup t

theorem checked900 : (table 900 6).all (fun e => decode 900 6 e.1 == some e.2) = true := by
  decide +kernel

theorem read900 (a : List Nat) (v : valid 900 a = true) :
    decode 900 6 (clock 1 a) = some a := by
  have h : a.prod = 900 ∧ good a := by
    simpa [valid,good,ps,List.all_eq_true] using v
  have l := depth_ok a h.2 6 (by rw [h.1]; decide +kernel)
  have m := covers a h.2
  rw [h.1,l] at m
  exact eq_of_beq (List.all_eq_true.mp checked900 (clock 1 a,a)
    (List.mem_map.mpr ⟨a,m,rfl⟩))

theorem unique900 (a b : List Nat) (va : valid 900 a = true) (vb : valid 900 b = true)
    (t : clock 1 a = clock 1 b) : a = b := by
  have h := read900 a va
  rw [t,read900 b vb] at h
  exact (Option.some.inj h).symm

theorem split720 :
    let a := [2,2,2,3,3,5,2]
    let b := [5,3,2,2,2,2,3]
    valid 720 a = true ∧ valid 720 b = true ∧ a ≠ b ∧
    clock 1 a = 471 ∧ clock 1 b = 471 ∧ readAt a 2 = 3 ∧ readAt b 2 = 6 := by
  decide +kernel
#print axioms unique900
#print axioms split720
end RouteWitness
