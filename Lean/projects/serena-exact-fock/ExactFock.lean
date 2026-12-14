import ArithmeticWalk

/-! Two bosonic modes in the unnormalised monomial basis.
The last coordinate indexes formal phase tags in a wheel of size q.
Restrict to Bounded arrays for polynomials. No complex scalars or Finsupp. -/
namespace Serena.ExactFock
open Serena.Arithmetic
abbrev Coeff (q : ℕ) := ℕ → ℕ → Fin q → ℤ
variable {q : ℕ}

def Bounded (D : ℕ) (f : Coeff q) : Prop :=
  ∀ m n j, D < m+n → f m n j = 0

def plus (f g : Coeff q) : Coeff q := fun m n j => f m n j + g m n j
def up (f : Coeff q) : Coeff q
  | 0, _, _ => 0
  | m+1, n, j => f m n j
def down (f : Coeff q) : Coeff q :=
  fun m n j => Int.ofNat (m+1) * f (m+1) n j
def swap (f : Coeff q) : Coeff q := fun m n j => f n m j
def upR (f : Coeff q) := swap (up (swap f))
def downR (f : Coeff q) := swap (down (swap f))
def number (f : Coeff q) := plus (up (down f)) (upR (downR f))

theorem up_bound {D : ℕ} {f : Coeff q} (h : Bounded D f) : Bounded (D+1) (up f) := by
  intro m n j ht
  cases m with
  | zero => rfl
  | succ m => exact h m n j (Nat.lt_of_succ_lt_succ (by rwa [Nat.succ_add] at ht))

theorem down_bound {D : ℕ} {f : Coeff q} (h : Bounded D f) : Bounded D (down f) := by
  intro m n j ht
  unfold down
  rw [h _ _ _ (by rw [Nat.succ_add]; exact Nat.lt_succ_of_lt ht), Int.mul_zero]

theorem swap_bound {D : ℕ} {f : Coeff q} (h : Bounded D f) : Bounded D (swap f) :=
  fun m n j e => h n m j (by rwa [Nat.add_comm])

theorem occupation (f : Coeff q) (m n : ℕ) (j : Fin q) :
    up (down f) m n j = Int.ofNat m * f m n j := by
  cases m with
  | zero => exact (Int.zero_mul _).symm
  | succ m => rfl

theorem ccr (f : Coeff q) :
    down (up f) = plus (up (down f)) f := by
  funext m n j
  rw [plus, occupation]
  change (Int.ofNat m + 1) * f m n j = _
  rw [Int.add_mul, Int.one_mul]

theorem ccr_right (f : Coeff q) :
    downR (upR f) = plus (upR (downR f)) f :=
  congrArg swap (ccr (swap f))

theorem mixed (f : Coeff q) : down (upR f) = upR (down f) := by
  funext m n j
  cases n with
  | zero => exact Int.mul_zero _
  | succ n => rfl

def vacuum (r : Fin q) : Coeff q
  | 0, 0, j => if j.val = r.val then 1 else 0
  | _, _, _ => 0

def photon (a b : Fin q) := plus (up (vacuum a)) (upR (vacuum b))

theorem left (a b j : Fin q) :
    photon a b 1 0 j = if j.val = a.val then 1 else 0 :=
  Int.add_zero _
theorem right (a b j : Fin q) :
    photon a b 0 1 j = if j.val = b.val then 1 else 0 :=
  Int.zero_add _

theorem support (a b : Fin q) (m n : ℕ) (j : Fin q) (ne : m+n ≠ 1) :
    photon a b m n j = 0 := by
  match m,n with
  | 0,0 => rfl
  | 0,1 => exact False.elim (ne rfl)
  | 1,0 => exact False.elim (ne rfl)
  | 0,_+2 => rfl
  | _+2,0 => rfl
  | u+1,v+1 => cases u <;> rfl

theorem finite (a b : Fin q) : Bounded 1 (photon a b) :=
  fun m n j h => support a b m n j (Nat.ne_of_gt h)

theorem count (f : Coeff q) (m n : ℕ) (j : Fin q) :
    number f m n j = Int.ofNat (m+n) * f m n j := by
  change up (down f) m n j + up (down (swap f)) n m j = _
  rw [occupation, occupation]
  exact (Int.add_mul (Int.ofNat m) (Int.ofNat n) (f m n j)).symm

theorem one_particle (a b : Fin q) : number (photon a b) = photon a b := by
  funext m n j
  rw [count]
  cases Nat.decEq (m+n) 1 with
  | isTrue h => rw [h]; exact Int.one_mul _
  | isFalse h => rw [support a b m n j h, Int.mul_zero]

theorem read_tag (a b j : Fin q) : photon a b 0 1 j = 1 ↔ j = b := by
  rw [right]
  split
  · rename_i h; exact ⟨fun _ => Fin.ext h, fun _ => rfl⟩
  · rename_i h
    exact ⟨fun e => False.elim ((by decide : (0 : ℤ) ≠ 1) e),
      fun e => False.elim (h (congrArg Fin.val e))⟩

def tag (w : Walk) : Fin w.wheel := ⟨w.residue, wrapped w⟩
def state (w : Walk) := photon (⟨0,w.positive⟩ : Fin w.wheel) (tag w)
theorem walker_count (w : Walk) : number (state w) = state w := one_particle _ _
theorem present (w : Walk) : state w 0 1 (tag w) = 1 := (read_tag _ _ _).mpr rfl
theorem recover_turn (w : Walk) (j : Fin w.wheel) (h : state w 0 1 j = 1) :
    fraction j.val w.wheel w.positive = w.turn := by
  have e : j = tag w := (read_tag _ _ _).mp h
  subst j
  rfl

theorem same_photon (a b c : Fin q) : photon a b = photon a c ↔ b = c := by
  constructor
  · intro e
    apply (read_tag a c b).mp
    rw [← e]
    exact (read_tag a b b).mpr rfl
  · intro e; rw [e]

theorem tooth_one : state (square 1 true) ≠ state (square 1 false) := by
  intro e
  have h := congrArg (fun f : Coeff 35 => f 0 1 ⟨10, by decide⟩) e
  exact (by decide : state (square 1 true) 0 1 ⟨10, by decide⟩ ≠
    state (square 1 false) 0 1 ⟨10, by decide⟩) h

theorem tooth_seven : state (square 7 true) = state (square 7 false) := by
  exact (same_photon (q := 35) ⟨0,by decide⟩ (tag (square 7 true))
    (tag (square 7 false))).mpr (Fin.ext (by decide))

#print axioms same_photon
#print axioms tooth_one
#print axioms tooth_seven
#print axioms ccr
#print axioms ccr_right
#print axioms mixed
#print axioms count
#print axioms finite
#print axioms one_particle
#print axioms walker_count
#print axioms present
#print axioms recover_turn
end Serena.ExactFock
