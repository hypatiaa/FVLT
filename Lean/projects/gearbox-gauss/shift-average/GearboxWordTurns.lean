import GearboxShiftAverage

/-! Hexagon 2612.05861v1, §IV A, equations (11)–(14) and (19).
Indices i,j start at zero. M is the word radix, L the half-word radix.
All four regions are summed over the same square with zero outside each mask.
The proof never defines the omitted phase by subtraction. -/
noncomputable section
namespace Ratioque.GearboxGauss.ShiftAverage.Words
open Finset
open scoped Matrix

def digit (M z i : ℕ) := (z / M^i) % M

lemma reconstruct_aux (M z r : ℕ) :
    (∑ i ∈ range r, M^i * digit M z i) + M^r * (z / M^r) = z := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, add_assoc, pow_succ, ← Nat.div_div_eq_div_mul,
        mul_assoc, ← mul_add, digit, Nat.mod_add_div]
    exact ih

lemma reconstruct {M z r : ℕ} (hz : z < M^r) :
    (∑ i ∈ range r, M^i * digit M z i) = z := by
  simpa only [Nat.div_eq_of_lt hz, mul_zero, add_zero] using reconstruct_aux M z r

/-- Kept terms (12), in turns. Y and X are the individual digits. -/
def kept (M L i j Y X : ℕ) : ℝ :=
  if j = i then (Y : ℝ) * X / M
  else if j = i+1 then (Y : ℝ) * (↑(X / L) : ℝ) / (M * (L : ℝ))
  else 0

/-- Restored terms (13), in turns. -/
def restored (M L i j Y X : ℕ) : ℝ :=
  if j = i+1 then (Y : ℝ) * (↑(X % L) : ℝ) / (M : ℝ)^2
  else if i+2 ≤ j then (Y : ℝ) * X / (M : ℝ)^(j-i+1)
  else 0

def whole (M i j Y X : ℕ) : ℕ :=
  if j < i then Y * X * M^(i-j-1) else 0

lemma fractional {M r i j : ℕ} (hm : 0 < M) (hj : j < r) (h : i ≤ j)
    (Y X : ℕ) :
    ((M : ℝ)^i * Y) * ((M : ℝ)^(r-1-j) * X) / (M : ℝ)^r =
    (Y : ℝ) * X / (M : ℝ)^(j-i+1) := by
  have hp : (0 : ℝ) < M := by positivity
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  have he : (M : ℝ)^i * (M : ℝ)^(r-1-j) * (M : ℝ)^(j-i+1) = (M : ℝ)^r := by
    rw [← pow_add, ← pow_add, show i + (r-1-j) + (j-i+1) = r by omega]
  linear_combination (Y : ℝ) * X * he

lemma pair_turns {M L r i j : ℕ} (hl : 2 ≤ L) (hm : M = L^2) (hj : j < r)
    (Y X : ℕ) :
    ((M : ℝ)^i * Y) * ((M : ℝ)^(r-1-j) * X) / (M : ℝ)^r =
    kept M L i j Y X + restored M L i j Y X + (whole M i j Y X : ℝ) := by
  have hpos : 0 < M := by rw [hm]; positivity
  by_cases h : j < i
  · simp only [kept, restored, whole, ite_eq_left h, ite_eq_right (show j ≠ i by omega),
      ite_eq_right (show j ≠ i+1 by omega), ite_eq_right (show ¬i+2 ≤ j by omega), zero_add]
    push_cast
    apply (div_eq_iff (by positivity)).mpr
    have he : (M : ℝ)^i * (M : ℝ)^(r-1-j) = (M : ℝ)^(i-j-1) * (M : ℝ)^r := by
      rw [← pow_add, ← pow_add, show i + (r-1-j) = i-j-1+r by omega]
    linear_combination (Y : ℝ) * X * he
  rw [fractional hpos hj (by omega), whole, ite_eq_right h, Nat.cast_zero, add_zero]
  rcases (show j = i ∨ j = i+1 ∨ i+2 ≤ j by omega) with hd | ha | hf
  · subst j
    simp [kept, restored]
  · subst j
    simp only [kept, restored, ite_eq_right (show i+1 ≠ i by omega), ite_true,
      show i+1-i+1 = 2 by omega]
    have hs : (X : ℝ) = (L : ℝ) * ↑(X / L) + ↑(X % L) := by
      exact_mod_cast (Nat.div_add_mod X L).symm
    rw [hm]
    push_cast
    field_simp
    linear_combination (Y : ℝ) * hs
  · simp [kept, restored, hf, show j ≠ i by omega, show j ≠ i+1 by omega]

/-- Input words run from most to least significant, output words in reverse. -/
def pairs {α : Type} [AddCommMonoid α] (M r : ℕ) (f : ℕ → ℕ → ℕ → ℕ → α)
    (x y : Fin (M^r)) : α :=
  ∑ i ∈ range r, ∑ j ∈ range r, f i j (digit M y.val i) (digit M x.val (r-1-j))

def Φ (M L r : ℕ) : Angle (M^r) :=
  fun x y => 2 * Real.pi * pairs M r (kept M L) x y

def R (M L r : ℕ) : Angle (M^r) :=
  fun x y => 2 * Real.pi * pairs M r (restored M L) x y

variable {M L r : ℕ}

/-- All digits come from the register indices themselves. -/
theorem product_turns (hl : 2 ≤ L) (hm : M = L^2) (x y : Fin (M^r)) :
    (x.val : ℝ) * y.val / (M : ℝ)^r =
    pairs M r (kept M L) x y + pairs M r (restored M L) x y +
      (pairs (α := ℕ) M r (whole M) x y : ℝ) := by
  have hx : (∑ j ∈ range r, (M : ℝ)^(r-1-j) * digit M x.val (r-1-j)) = x.val := by
    rw [sum_range_reflect (fun k => (M : ℝ)^k * digit M x.val k) r]
    exact_mod_cast reconstruct x.isLt
  have hy : (∑ i ∈ range r, (M : ℝ)^i * digit M y.val i) = y.val := by
    exact_mod_cast reconstruct y.isLt
  conv_lhs =>
    rw [mul_comm, ← hy, ← hx, sum_mul_sum]
  unfold pairs
  simp only [Nat.cast_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j hj
  exact pair_turns hl hm (mem_range.mp hj) _ _

/-- The signed witness in split_iff_turns is minus the omitted integer triangle. -/
theorem integer_turns (hl : 2 ≤ L) (hm : M = L^2) (x y : Fin (M^r)) :
    Φ M L r x y + R M L r x y =
      full x y + ((-(pairs (α := ℕ) M r (whole M) x y : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
  unfold Φ R full
  push_cast
  linear_combination -(2 * Real.pi) * product_turns hl hm x y

lemma dim (hl : 2 ≤ L) (hm : M = L^2) (hr : 0 < r) : 2 ≤ M^r := by
  apply Nat.one_lt_pow (by omega)
  rw [hm]
  exact Nat.one_lt_pow (by decide) hl

variable [NeZero (M^r)]

/-- Eq. (14) for the independently defined phases (12) and (13). -/
theorem eq14 (hl : 2 ≤ L) (hm : M = L^2) (hr : 0 < r) :
    Split (Φ M L r) (R M L r) := by
  apply (split_iff_turns (dim hl hm hr) _ _).mpr
  intro x y
  exact ⟨-(pairs (α := ℕ) M r (whole M) x y : ℤ), integer_turns hl hm x y⟩

/-- Eq. (19) with no phase-splitting hypothesis. -/
theorem word_IV_2 (hl : 2 ≤ L) (hm : M = L^2) (hr : 0 < r) (A : Mat (M^r)) :
    (fun y x => average (Φ M L r) (R M L r) A x y : Mat (M^r)) =
      (Matrix.trace ((V (Φ M L r))ᴴ * A) / ((M^r : ℕ) : ℂ)) • S (M^r) :=
  matrix_IV_2 (dim hl hm hr) (eq14 hl hm hr) A

/-- For q = 2b and P = qr the paper's register has precisely M^r entries. -/
lemma binary_size (b s : ℕ) : (2^(2*b) : ℕ)^s = 2^(2*b*s) := (pow_mul 2 (2*b) s).symm

/-- Binary specialization with b bits in each half-word and s words. -/
theorem binary_IV_2 {b s : ℕ} (hb : 0 < b) (hs : 0 < s)
    (A : Mat ((2^(2*b))^s)) :
    (fun y x => average (Φ (2^(2*b)) (2^b) s) (R (2^(2*b)) (2^b) s) A x y :
      Mat ((2^(2*b))^s)) =
      (Matrix.trace ((V (Φ (2^(2*b)) (2^b) s))ᴴ * A) / (((2^(2*b))^s : ℕ) : ℂ)) •
        S ((2^(2*b))^s) := by
  apply word_IV_2 _ _ hs
  · exact Nat.one_lt_pow (by omega) (by decide)
  · rw [Nat.mul_comm 2 b, pow_mul]

end Ratioque.GearboxGauss.ShiftAverage.Words
open Ratioque.GearboxGauss.ShiftAverage.Words
#print axioms product_turns
#print axioms integer_turns
#print axioms eq14
#print axioms word_IV_2
#print axioms binary_IV_2
