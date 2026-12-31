import TwistOffset
noncomputable section
namespace FloorPhase

def compose (a b : ℝ × (ℝ → ℝ)) : ℝ × (ℝ → ℝ) :=
  (a.1+b.1, fun x => a.2 (x+b.1) + b.2 x)

theorem assoc (a b c : ℝ × (ℝ → ℝ)) :
    compose (compose a b) c = compose a (compose b c) := by
  apply Prod.ext
  · simp [compose,add_assoc]
  · funext x
    simp only [compose]
    rw [show x+c.1+b.1 = x+(b.1+c.1) by ring, add_assoc]

def read (a : ℝ × (ℝ → ℝ)) : ℝ := a.2 (-(⌊a.1⌋ : ℝ))

theorem shift (a : ℝ × (ℝ → ℝ)) (m : ℤ) (q : ℝ → ℝ)
    (hq : ∀ k : ℤ, ∃ j : ℤ, q k = j) :
    ∃ j : ℤ, read (compose a (m,q)) = read a + j := by
  obtain ⟨j,hj⟩ := hq (-(⌊a.1⌋ + m))
  refine ⟨j,?_⟩
  simp only [read,compose,Int.floor_add_intCast]
  push_cast at hj ⊢
  rw [hj,show -((⌊a.1⌋ : ℝ)+m)+m = -(⌊a.1⌋ : ℝ) by ring]

theorem evaluate (x : ℝ) (P : ℝ → ℝ) :
    read (x,fun y => P (-y)) = P ⌊x⌋ := by
  simp [read]

theorem stable (x y r : ℝ) (a : (⌊x⌋ : ℝ)+r < x)
    (b : x+r < (⌊x⌋ : ℝ)+1) (h : |x-y| ≤ r) (P : ℝ → ℝ) :
    read (y,fun z => P (-z)) = P ⌊x⌋ := by
  rw [evaluate]
  have t : ⌊y⌋=⌊x⌋ := by
    rw [Int.floor_eq_iff]
    rw [abs_le] at h
    constructor <;> linarith
  rw [t]

theorem count (u v : ℝ) (h : u ≤ v) (w : v-u < 1) :
    ⌊v⌋=⌊u⌋ ∨ ⌊v⌋=⌊u⌋+1 := by
  have a := Int.lt_floor_add_one u
  have b := Int.floor_le v
  have c := Int.floor_mono h
  have z : ⌊v⌋ < ⌊u⌋+2 := by exact_mod_cast (show (⌊v⌋ : ℝ) < (⌊u⌋ : ℝ)+2 by linarith)
  omega

theorem single (u v : ℝ) (w : v-u < 1) (m : ℤ)
    (hu : (⌊u⌋ : ℝ) < u) (hv : (⌊v⌋ : ℝ) < v) :
    (u ≤ (m : ℝ) ∧ (m : ℝ) < v) ↔ (m=⌊v⌋ ∧ ⌊v⌋=⌊u⌋+1) := by
  have a := Int.lt_floor_add_one u
  have b := Int.lt_floor_add_one v
  constructor
  · rintro ⟨p,q⟩
    have l : ⌊u⌋ < m := by exact_mod_cast (show (⌊u⌋ : ℝ) < m by linarith)
    have t : m < ⌊v⌋+1 := by exact_mod_cast (show (m : ℝ) < (⌊v⌋ : ℝ)+1 by linarith)
    have z : ⌊v⌋ < ⌊u⌋+2 := by exact_mod_cast (show (⌊v⌋ : ℝ) < (⌊u⌋ : ℝ)+2 by linarith)
    omega
  · rintro ⟨rfl,t⟩
    refine ⟨?_,hv⟩
    rw [t,Int.cast_add,Int.cast_one]
    exact a.le

theorem split (u v : ℝ) (z : ℂ) :
    ((⌊v⌋ : ℂ) - (⌊u⌋ : ℂ))*z =
      ((v-u : ℝ) : ℂ)*z + ((Int.fract u - Int.fract v : ℝ) : ℂ)*z := by
  simp only [Int.fract]
  push_cast
  ring

end FloorPhase

#print axioms FloorPhase.assoc
#print axioms FloorPhase.shift
#print axioms FloorPhase.evaluate
#print axioms FloorPhase.stable
#print axioms FloorPhase.single
#print axioms FloorPhase.split
#print axioms FloorPhase.count
