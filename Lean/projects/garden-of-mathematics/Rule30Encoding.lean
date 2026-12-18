import Std

/-! Independent of Returns and of any
    finite recording. Increasing integer addresses point east. -/

namespace GardenLift.Rule30

set_option autoImplicit false
set_option maxHeartbeats 8000000

/-- The local Rule 30 truth function, with arguments west, center, east. -/
def localRule (l c r : Bool) : Bool := l ^^ (c || r)

/-- The infinite, zero-background, single-seed cellular automaton. -/
def cell : Nat → Int → Bool
  | 0, j => decide (j = 0)
  | t+1, j => localRule (cell t (j-1)) (cell t j) (cell t (j+1))

/-- Exact copy of the natural-number update used in GardenLift.generate. -/
def step (r : Nat) : Nat := (r <<< 2) ^^^ ((r <<< 1) ||| r)

def row : Nat → Nat
  | 0 => 1
  | t+1 => step (row t)

/-- Zero extension is essential: Int.toNat alone would alias negative
    addresses to the occupied bit zero. -/
def zbit (r : Nat) (i : Int) : Bool :=
  if 0 ≤ i then r.testBit i.toNat else false

theorem zbit_shiftLeft (r k : Nat) (i : Int) :
    zbit (r <<< k) i = zbit r (i - (k : Int)) := by
  by_cases hi : 0 ≤ i
  · by_cases hk : (k : Int) ≤ i
    · have hs : 0 ≤ i - (k : Int) := by omega
      have hn : k ≤ i.toNat := by omega
      have he : (i - (k : Int)).toNat = i.toNat - k := by omega
      simp [zbit, hi, hk, hn, he, Nat.testBit_shiftLeft]
    · have hs : ¬ 0 ≤ i - (k : Int) := by omega
      have hn : ¬ k ≤ i.toNat := by omega
      simp [zbit, hi, hk, hn, Nat.testBit_shiftLeft]
  · have hs : ¬ 0 ≤ i - (k : Int) := by omega
    simp only [zbit, ite_eq_right hi, ite_eq_right hs]

theorem zbit_xor (r s : Nat) (i : Int) :
    zbit (r ^^^ s) i = (zbit r i ^^ zbit s i) := by
  by_cases hi : 0 ≤ i <;> simp [zbit, hi, Nat.testBit_xor]

theorem zbit_or (r s : Nat) (i : Int) :
    zbit (r ||| s) i = (zbit r i || zbit s i) := by
  by_cases hi : 0 ≤ i <;> simp [zbit, hi, Nat.testBit_or]

theorem zbit_one (i : Int) : zbit 1 i = decide (i = 0) := by
  by_cases hi : 0 ≤ i
  · simp only [zbit, ite_eq_left hi]
    change Nat.testBit (2^0) i.toNat = decide (i = 0)
    rw [Nat.testBit_two_pow]
    by_cases hz : i = 0
    · subst i
      rfl
    · have hn : (0 : Nat) ≠ i.toNat := by omega
      simp [hz, hn]
  · have hz : i ≠ 0 := by omega
    simp [zbit, hi, hz]

/-- A bit-local identity for EVERY natural row, independent of the seed. -/
theorem zbit_step (r : Nat) (i : Int) :
    zbit (step r) i =
      localRule (zbit r (i-2)) (zbit r (i-1)) (zbit r i) := by
  simp only [step, localRule, zbit_xor, zbit_or, zbit_shiftLeft]
  rfl

theorem row_succ (t : Nat) :
    row (t+1) = (row t <<< 2) ^^^ ((row t <<< 1) ||| row t) := rfl

/-- Main result: no time bound, no spatial bound, no periodicity assumption. -/
theorem encode_all (t : Nat) (j : Int) :
    zbit (row t) ((t : Int) + j) = cell t j := by
  induction t generalizing j with
  | zero => simpa [row, cell] using zbit_one j
  | succ t ih =>
      have hL : ((t+1 : Nat) : Int) + j - 2 = (t : Int) + (j-1) := by omega
      have hC : ((t+1 : Nat) : Int) + j - 1 = (t : Int) + j := by omega
      have hR : ((t+1 : Nat) : Int) + j = (t : Int) + (j+1) := by omega
      -- Use explicit rewrites: applying hR inside hL/hC before hL/hC
      -- would change the arithmetic shape of the other arguments.
      change zbit (step (row t)) (((t+1 : Nat) : Int) + j) =
        localRule (cell t (j-1)) (cell t j) (cell t (j+1))
      rw [zbit_step, hL, hC, hR]
      simp only [ih]

/-- The natural-index formulation never truncates a negative address. -/
theorem bit_position (t : Nat) (j : Int) (h : 0 ≤ (t : Int) + j) :
    (row t).testBit ((t : Int) + j).toNat = cell t j := by
  simpa only [zbit, ite_eq_left h] using encode_all t j

/-- Equivalent form covering every natural bit index (including high zeros). -/
theorem bit_eq_cell (t k : Nat) :
    (row t).testBit k = cell t ((k : Int) - (t : Int)) := by
  have h := encode_all t ((k : Int) - (t : Int))
  have he : (t : Int) + ((k : Int) - (t : Int)) = (k : Int) := by omega
  rw [he] at h
  simpa [zbit] using h

/-- Independent causal-cone argument on the infinite CA itself. -/
theorem cell_outside_left (t : Nat) (j : Int) (h : j < -(t : Int)) :
    cell t j = false := by
  induction t generalizing j with
  | zero =>
      have hn : j ≠ 0 := by omega
      simp [cell, hn]
  | succ t ih =>
      have hl : j-1 < -(t : Int) := by omega
      have hc : j < -(t : Int) := by omega
      have hr : j+1 < -(t : Int) := by omega
      simp only [cell, localRule, ih (j-1) hl, ih j hc, ih (j+1) hr] <;> rfl

theorem cell_outside_right (t : Nat) (j : Int) (h : (t : Int) < j) :
    cell t j = false := by
  induction t generalizing j with
  | zero =>
      have hn : j ≠ 0 := by omega
      simp [cell, hn]
  | succ t ih =>
      have hl : (t : Int) < j-1 := by omega
      have hc : (t : Int) < j := by omega
      have hr : (t : Int) < j+1 := by omega
      simp only [cell, localRule, ih (j-1) hl, ih j hc, ih (j+1) hr] <;> rfl

theorem cell_outside (t : Nat) (j : Int)
    (h : j < -(t : Int) ∨ (t : Int) < j) : cell t j = false := by
  rcases h with h | h
  · exact cell_outside_left t j h
  · exact cell_outside_right t j h

theorem cell_left (t : Nat) : cell t (-(t : Int)) = true := by
  induction t with
  | zero => decide
  | succ t ih =>
      have hl : -((t+1 : Nat) : Int)-1 < -(t : Int) := by omega
      have hc : -((t+1 : Nat) : Int) < -(t : Int) := by omega
      have hr : -((t+1 : Nat) : Int)+1 = -(t : Int) := by omega
      change localRule (cell t (-((t+1 : Nat) : Int)-1))
        (cell t (-((t+1 : Nat) : Int)))
        (cell t (-((t+1 : Nat) : Int)+1)) = true
      rw [cell_outside_left t _ hl, cell_outside_left t _ hc, hr, ih] <;> rfl

theorem cell_right (t : Nat) : cell t (t : Int) = true := by
  induction t with
  | zero => decide
  | succ t ih =>
      have hl : ((t+1 : Nat) : Int)-1 = (t : Int) := by omega
      have hc : (t : Int) < ((t+1 : Nat) : Int) := by omega
      have hr : (t : Int) < ((t+1 : Nat) : Int)+1 := by omega
      change localRule (cell t (((t+1 : Nat) : Int)-1))
        (cell t ((t+1 : Nat) : Int))
        (cell t (((t+1 : Nat) : Int)+1)) = true
      rw [hl, ih, cell_outside_right t _ hc, cell_outside_right t _ hr] <;> rfl

theorem row_low (t : Nat) : (row t).testBit 0 = true := by
  rw [bit_eq_cell]
  simpa using cell_left t

theorem row_high (t : Nat) : (row t).testBit (2*t) = true := by
  rw [bit_eq_cell]
  have he : ((2*t : Nat) : Int) - (t : Int) = (t : Int) := by omega
  rw [he]
  exact cell_right t

theorem row_above (t k : Nat) (h : 2*t < k) : (row t).testBit k = false := by
  rw [bit_eq_cell]
  exact cell_outside_right t _ (by omega)

theorem row_width (t : Nat) :
    2^(2*t) ≤ row t ∧ row t < 2^(2*t+1) := by
  constructor
  · exact Nat.ge_two_pow_of_testBit (row_high t)
  · apply Nat.lt_pow_two_of_testBit
    intro k hk
    exact row_above t k (by omega)

theorem row_center (t : Nat) : (row t).testBit t = cell t 0 := by
  rw [bit_eq_cell]
  simp

theorem row_east (t : Nat) : (row t).testBit (t+1) = cell t 1 := by
  rw [bit_eq_cell]
  have he : ((t+1 : Nat) : Int) - (t : Int) = 1 := by omega
  rw [he]

/-- For any row, the expression in Returns.generate is the XOR of two bits,
    encoded as the natural number 0 or 1. -/
theorem diff_bits (r t : Nat) :
    ((r >>> t) ^^^ (r >>> (t+1))) % 2 =
      (r.testBit t ^^ r.testBit (t+1)).toNat := by
  have h := Nat.toNat_testBit ((r >>> t) ^^^ (r >>> (t+1))) 0
  simpa only [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_zero,
    Nat.pow_zero, Nat.div_one] using h.symm

def caDiff (t : Nat) : Nat := (cell t 0 ^^ cell t 1).toNat

theorem diff_row (t : Nat) :
    ((row t >>> t) ^^^ (row t >>> (t+1))) % 2 = caDiff t := by
  simp only [diff_bits, row_center, row_east, caDiff]

#print axioms zbit_step
#print axioms encode_all
#print axioms cell_outside
#print axioms row_width
#print axioms diff_row

end GardenLift.Rule30




