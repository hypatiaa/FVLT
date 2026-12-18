import Std
namespace FVLT.Momentum
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

abbrev N := 720720
def fold (x : Nat) := min (x % N) ((N - x % N) % N)
def step (b : Bool) (x : Nat) := fold ((if b then 46063 else 17) * x)
def sq (x : Nat) := x*x % N

theorem reduce (x : Nat) : sq (x % N) = sq x := by
  unfold sq
  exact (Nat.mul_mod x x N).symm

theorem reflect (x : Nat) (h : x ≤ N) : sq (N-x) = sq x := by
  have e : (N-x)*(N-x) + N*(2*x) = x*x + N*N := by
    calc
      _ = (N-x)*(N-x) + (x+(N-x))*(2*x) := by rw [Nat.add_sub_of_le h]
      _ = x*x + (x+(N-x))*(x+(N-x)) := by simp only [Nat.add_mul, Nat.mul_add, Nat.two_mul]; ac_rfl
      _ = _ := by rw [Nat.add_sub_of_le h]
  have a := congrArg (fun t => t % N) e
  simpa [sq, Nat.add_mod] using a

theorem folded (x : Nat) : sq (fold x) = sq x := by
  unfold fold
  rcases Nat.le_total (x % N) ((N-x%N)%N) with h|h
  · rw [Nat.min_eq_left h, reduce]
  · rw [Nat.min_eq_right h, reduce, reflect _ (Nat.le_of_lt (Nat.mod_lt x (by decide : 0 < N))), reduce]

theorem mulSq (a x : Nat) : sq (a*x) = sq a * sq x % N := by
  unfold sq
  rw [show a*x*(a*x) = a*a*(x*x) by ac_rfl]
  exact Nat.mul_mod _ _ _

def advance (z : Nat) := 289*z % N
theorem transport (b : Bool) (x : Nat) : sq (step b x) = advance (sq x) := by
  unfold step
  rw [folded, mulSq]
  cases b <;> rfl

def run : List Bool → Nat → Nat
  | [], x => x
  | b::bs, x => run bs (step b x)
def ticks : Nat → Nat → Nat
  | 0, z => z
  | n+1, z => ticks n (advance z)
theorem command_free (bs : List Bool) (x : Nat) :
    sq (run bs x) = ticks bs.length (sq x) := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih => rw [run, ih, transport, List.length_cons, ticks]

theorem inverse (z : Nat) : 109729 * advance z % N = z % N := by
  unfold advance N
  omega

theorem collision (z : Nat) : advance (advance z) = z % N ↔ z % 1001 = 0 := by
  unfold advance N
  omega

theorem squareTest (x : Nat) : sq x % 1001 = 0 ↔ x % 1001 = 0 := by
  have h : ∀ i : Fin 1001, i.val * i.val % 1001 = 0 ↔ i.val = 0 := by decide +kernel
  have a := h ⟨x%1001, Nat.mod_lt _ (by decide)⟩
  change (x%1001)*(x%1001)%1001 = 0 ↔ x%1001 = 0 at a
  rw [← Nat.mul_mod] at a
  unfold sq N
  omega

theorem reverse_possible (b : Bool) (x : Nat) :
    sq x = advance (sq (step b x)) ↔ x % 1001 = 0 := by
  rw [transport, eq_comm, ← squareTest x, ← collision (sq x), show sq x % N = sq x from Nat.mod_mod (x*x) N]

theorem blind720 (z : Nat) : advance (advance z) % 720 = z % 720 := by
  unfold advance N
  omega

-- Measured multiplicative displacement on an edge with an inverse witness.
def ratio (inv y : Nat) := inv * sq y % N
theorem momentum (b : Bool) (x inv : Nat) (h : inv * sq x % N = 1) :
    ratio inv (step b x) = 289 := by
  unfold ratio
  rw [transport]
  unfold advance
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
    show inv*(289*sq x) = 289*(inv*sq x) by ac_rfl,
    Nat.mul_mod 289, h]
  rfl

-- Any relabelling-equivariant map of the regular multiplicative action is a multiplier.
theorem symmetry (F : Nat → Nat)
    (h : ∀ a x, F (a*x % N) = a * F x % N) (x : Nat) :
    F (x % N) = x * F 1 % N := by simpa using h x 1

theorem reversible_choices :
    (∀ z, advance (109729*z % N) = z % N) ∧ advance 1 ≠ 109729 % N := by
  constructor
  · intro z
    unfold advance N
    omega
  · decide

theorem ticks_add (m n x : Nat) : ticks (m+n) x = ticks n (ticks m x) := by
  induction m generalizing x with
  | zero => simp [ticks]
  | succ m ih => rw [Nat.succ_add, ticks, ticks, ih]

theorem cycle (n : Nat) : ticks n (sq 911) = ticks (n%30) (sq 911) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 30
    · rw [Nat.mod_eq_of_lt h]
    have e : ticks 30 (sq 911) = sq 911 := by decide +kernel
    calc
      _ = ticks (30+(n-30)) (sq 911) := by rw [Nat.add_sub_of_le (by omega : 30 ≤ n)]
      _ = ticks ((n-30)%30) (sq 911) := by rw [ticks_add, e, ih (n-30) (by omega)]
      _ = _ := by rw [show (n-30)%30 = n%30 by omega]

theorem return_iff (bs : List Bool) : sq (run bs 911) = sq 911 ↔ 30 ∣ bs.length := by
  rw [command_free, cycle]
  have h : ∀ i : Fin 30, ticks i.val (sq 911) = sq 911 ↔ i.val = 0 := by decide +kernel
  exact (h ⟨_, Nat.mod_lt bs.length (by decide : 0 < 30)⟩).trans Nat.dvd_iff_mod_eq_zero.symm

theorem lost_bit :
    run (List.replicate 60 false) 911 = 911 ∧
    run (true :: List.replicate 59 false) 911 = 179089 ∧
    sq 911 = sq 179089 := by decide +kernel

theorem scaling (k a x : Nat) : k*(a*x%N)%N = a*(k*x%N)%N := by
  have drop (u v : Nat) : u*(v%N)%N = u*v%N := by
    rw [Nat.mul_mod u (v%N), Nat.mod_mod, ← Nat.mul_mod]
  rw [drop, drop a, show k*(a*x) = a*(k*x) by ac_rfl]

theorem tick_cancel (m x y : Nat) (hx : x < N) (hy : y < N) :
    ticks m x = ticks m y ↔ x = y := by
  induction m generalizing x y with
  | zero => exact Iff.rfl
  | succ m ih =>
    rw [ticks, ticks, ih (advance x) (advance y) (Nat.mod_lt _ (by decide : 0 < N)) (Nat.mod_lt _ (by decide : 0 < N))]
    refine ⟨fun h => ?_, congrArg advance⟩
    have e := congrArg (fun z => 109729*z%N) h
    change 109729 * advance x % N = 109729 * advance y % N at e
    rwa [inverse, inverse, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at e

theorem window (bs cs : List Bool) :
    sq (run (bs ++ cs) 911) = sq (run bs 911) ↔ 30 ∣ cs.length := by
  rw [← return_iff cs, command_free, command_free bs, List.length_append, Nat.add_comm,
    ticks_add, ← command_free cs, tick_cancel bs.length (sq (run cs 911)) (sq 911) (Nat.mod_lt _ (by decide : 0 < N))
      (Nat.mod_lt _ (by decide : 0 < N))]

#print axioms window
#print axioms scaling
#print axioms momentum
#print axioms reverse_possible
#print axioms return_iff
#print axioms lost_bit
end FVLT.Momentum

