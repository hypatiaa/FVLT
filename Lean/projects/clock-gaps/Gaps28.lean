import Init

namespace MicaGaps28

/-! ### Track 1: Smooth-Band Occupation & Isolation Lemmas -/

theorem smooth_isolation_threshold (y n : Nat) (hy : 1 ≤ y) (hn : 16 * (y * y * y) ≤ n) :
    (2 * y) * (2 * y) ≤ n := by
  have hy2 : y * y ≤ y * y * y := by
    have h1 : y * y * 1 ≤ y * y * y := Nat.mul_le_mul_left (y * y) hy
    omega
  have h4 : (2 * y) * (2 * y) = 4 * (y * y) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm y 2 y, ← Nat.mul_assoc]
  omega

theorem occupation_one_no_cancel (E O : Nat) (h : E + O = 1) :
    ((E : Int) - (O : Int)) * ((E : Int) - (O : Int))
    = ((E : Int) + (O : Int)) * ((E : Int) + (O : Int)) := by
  have hcases : E = 0 ∨ O = 0 := by omega
  rcases hcases with rfl | rfl <;> simp [Int.neg_mul, Int.mul_neg]

theorem occupation_two_mixed_vanishes (E O : Nat) (hE : E = 1) (hO : O = 1) :
    ((E : Int) - (O : Int)) * ((E : Int) - (O : Int)) = 0 := by
  subst hE; subst hO; decide

/-! ### Track 2: Exact Rescaling, Hall Cut & Vaughan Block-Energy Split -/

theorem rescaling_gcd_iff (g u v : Nat) (hg : 0 < g) :
    Nat.gcd (g * u) (g * v) = g ↔ Nat.gcd u v = 1 := by
  rw [Nat.gcd_mul_left]
  constructor
  · intro h
    have h1 : g * Nat.gcd u v = g * 1 := by omega
    exact Nat.eq_of_mul_eq_mul_left hg h1
  · intro h
    rw [h, Nat.mul_one]

theorem rescaling_gap_eq (g u v : Nat) (hg : 0 < g) :
    (g * v - g * u) / g = v - u := by
  rw [← Nat.mul_sub_left_distrib, Nat.mul_div_right _ hg]

theorem hall_cut_positive_iff (exc G : Nat) :
    0 < exc - G ↔ G < exc := by
  omega

theorem vaughan_block_energy_split (sI sII : Int) :
    (sI + sII) * (sI + sII) = sI * sI + sII * sII + 2 * (sI * sII) := by
  simp [Int.add_mul, Int.mul_add, Int.two_mul]
  rw [Int.mul_comm sII sI]
  omega

def sumSqPair : List (Int × Int) → Int
  | [] => 0
  | (a, b) :: rest => (a + b) * (a + b) + sumSqPair rest

def sumSqFst : List (Int × Int) → Int
  | [] => 0
  | (a, _) :: rest => a * a + sumSqFst rest

def sumSqSnd : List (Int × Int) → Int
  | [] => 0
  | (_, b) :: rest => b * b + sumSqSnd rest

def sumMixed : List (Int × Int) → Int
  | [] => 0
  | (a, b) :: rest => a * b + sumMixed rest

theorem vaughan_list_energy_split (bs : List (Int × Int)) :
    sumSqPair bs = sumSqFst bs + sumSqSnd bs + 2 * sumMixed bs := by
  induction bs with
  | nil => simp [sumSqPair, sumSqFst, sumSqSnd, sumMixed]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [sumSqPair, sumSqFst, sumSqSnd, sumMixed]
    have hpt := vaughan_block_energy_split a b
    omega

end MicaGaps28

#print axioms MicaGaps28.smooth_isolation_threshold
#print axioms MicaGaps28.occupation_one_no_cancel
#print axioms MicaGaps28.occupation_two_mixed_vanishes
#print axioms MicaGaps28.rescaling_gcd_iff
#print axioms MicaGaps28.rescaling_gap_eq
#print axioms MicaGaps28.hall_cut_positive_iff
#print axioms MicaGaps28.vaughan_block_energy_split
#print axioms MicaGaps28.vaughan_list_energy_split
