import Init

namespace MicaDyadic27

/-! ### Part 1: Investigation 1 — Discrete Cauchy-Schwarz Obstruction & Odd-Shift Sibling Vanishing -/

def sumInt : List Int → Int
  | [] => 0
  | b :: bs => b + sumInt bs

def sumSqInt : List Int → Int
  | [] => 0
  | b :: bs => b * b + sumSqInt bs

theorem sq_nonneg_int (z : Int) : 0 ≤ z * z := by
  have h : ((z.natAbs * z.natAbs : Nat) : Int) = z * z := by
    rw [Int.natCast_mul, Int.natAbs_mul_self']
  omega

theorem cauchy_schwarz_blocks (bs : List Int) :
    sumInt bs * sumInt bs ≤ (bs.length : Int) * sumSqInt bs := by
  induction bs with
  | nil => simp [sumInt, sumSqInt]
  | cons b rest ih =>
    simp only [sumInt, sumSqInt, List.length_cons]
    cases hlen : rest.length with
    | zero =>
      have hnil : rest = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      simp [sumInt, sumSqInt]
    | succ k =>
      rw [hlen] at ih
      have hm_pos : (0 : Int) < ((k + 1 : Nat) : Int) := by omega
      have hdiff_sq : 0 ≤ (((k + 1 : Nat) : Int) * b - sumInt rest) * (((k + 1 : Nat) : Int) * b - sumInt rest) :=
        sq_nonneg_int _
      have hih : 0 ≤ ((k + 1 : Nat) : Int) * sumSqInt rest - sumInt rest * sumInt rest := by omega
      have hprod : 0 ≤ (((k + 1 : Nat) : Int) + 1) * (((k + 1 : Nat) : Int) * sumSqInt rest - sumInt rest * sumInt rest) :=
        Int.mul_nonneg (by omega) hih
      have hid :
          ((k + 1 : Nat) : Int) * ((((k + 1 : Nat) : Int) + 1) * (b * b + sumSqInt rest) - (b + sumInt rest) * (b + sumInt rest))
          = (((k + 1 : Nat) : Int) * b - sumInt rest) * (((k + 1 : Nat) : Int) * b - sumInt rest)
            + (((k + 1 : Nat) : Int) + 1) * (((k + 1 : Nat) : Int) * sumSqInt rest - sumInt rest * sumInt rest) := by
        grind
      have hnonneg : 0 ≤ ((k + 1 : Nat) : Int) * ((((k + 1 : Nat) : Int) + 1) * (b * b + sumSqInt rest) - (b + sumInt rest) * (b + sumInt rest)) := by
        omega
      have hstep : 0 ≤ (((k + 1 : Nat) : Int) + 1) * (b * b + sumSqInt rest) - (b + sumInt rest) * (b + sumInt rest) := by
        apply Decidable.byContradiction
        intro hlt
        have hneg : (((k + 1 : Nat) : Int) + 1) * (b * b + sumSqInt rest) - (b + sumInt rest) * (b + sumInt rest) < 0 := by omega
        have hmul_neg : ((k + 1 : Nat) : Int) * ((((k + 1 : Nat) : Int) + 1) * (b * b + sumSqInt rest) - (b + sumInt rest) * (b + sumInt rest)) < 0 :=
          Int.mul_neg_of_pos_of_neg hm_pos hneg
        omega
      have hcast : (((k + 1 + 1 : Nat) : Int)) = ((k + 1 : Nat) : Int) + 1 := by omega
      rw [hcast]
      omega

theorem dyadic_block_quasi_rh_obstruction (M : Nat) (bs : List Int) (B_bound : Int)
    (hlen : bs.length = M) (hS2 : sumSqInt bs ≤ B_bound) :
    sumInt bs * sumInt bs ≤ (M : Int) * B_bound := by
  have hcs := cauchy_schwarz_blocks bs
  rw [hlen] at hcs
  have hmul : (M : Int) * sumSqInt bs ≤ (M : Int) * B_bound :=
    Int.mul_le_mul_of_nonneg_left hS2 (by omega)
  omega

theorem odd_shift_sibling_vanishes (e h : Nat)
    (he : Nat.gcd e 6 = 1) (heh : Nat.gcd (e + h) 6 = 1) :
    h % 2 = 0 := by
  have h2e : ¬ (2 ∣ e) := by
    intro hdvd
    have h2g : 2 ∣ Nat.gcd e 6 := Nat.dvd_gcd hdvd (by decide)
    rw [he] at h2g
    exact absurd (Nat.le_of_dvd (by decide) h2g) (by decide)
  have h2eh : ¬ (2 ∣ e + h) := by
    intro hdvd
    have h2g : 2 ∣ Nat.gcd (e + h) 6 := Nat.dvd_gcd hdvd (by decide)
    rw [heh] at h2g
    exact absurd (Nat.le_of_dvd (by decide) h2g) (by decide)
  omega

/-! ### Part 2: Investigation 2 — Cross-Layer Isolate Signs vs Single-Omega Subset -/

theorem cross_layer_gap_eq (E O : Int) :
    (E + O) * (E + O) - (E - O) * (E - O) = 4 * (E * O) := by
  simp [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  rw [Int.mul_comm O E]
  omega

theorem cross_layer_le_unsigned (E O : Nat) :
    ((E : Int) - (O : Int)) * ((E : Int) - (O : Int))
    ≤ ((E : Int) + (O : Int)) * ((E : Int) + (O : Int)) := by
  have h := cross_layer_gap_eq (E : Int) (O : Int)
  have hEO : 0 ≤ (E : Int) * (O : Int) := Int.mul_nonneg (by omega) (by omega)
  omega

theorem singleton_isolate_no_cancel (E O : Nat) (h : E + O = 1) :
    ((E : Int) - (O : Int)) * ((E : Int) - (O : Int))
    = ((E : Int) + (O : Int)) * ((E : Int) + (O : Int)) := by
  have hcases : E = 0 ∨ O = 0 := by omega
  rcases hcases with rfl | rfl <;> simp [Int.neg_mul, Int.mul_neg]

theorem same_parity_isolate_no_cancel (E O : Nat) (h : E = 0 ∨ O = 0) :
    ((E : Int) - (O : Int)) * ((E : Int) - (O : Int))
    = ((E : Int) + (O : Int)) * ((E : Int) + (O : Int)) := by
  rcases h with rfl | rfl <;> simp [Int.neg_mul, Int.mul_neg]

theorem mixed_parity_strict_cancel (E O : Nat) (hE : 0 < E) (hO : 0 < O) :
    ((E : Int) - (O : Int)) * ((E : Int) - (O : Int))
    < ((E : Int) + (O : Int)) * ((E : Int) + (O : Int)) := by
  have hgap := cross_layer_gap_eq (E : Int) (O : Int)
  have hEO : 0 < (E : Int) * (O : Int) := Int.mul_pos (by omega) (by omega)
  omega

def weightedSigned : List (Nat × Nat × Nat) → Int
  | [] => 0
  | (n, E, O) :: rest =>
      (n : Int) * (((E : Int) - (O : Int)) * ((E : Int) - (O : Int))) + weightedSigned rest

def weightedUnsigned : List (Nat × Nat × Nat) → Int
  | [] => 0
  | (n, E, O) :: rest =>
      (n : Int) * (((E : Int) + (O : Int)) * ((E : Int) + (O : Int))) + weightedUnsigned rest

theorem weighted_signed_le_unsigned (pkts : List (Nat × Nat × Nat)) :
    weightedSigned pkts ≤ weightedUnsigned pkts := by
  induction pkts with
  | nil => simp [weightedSigned, weightedUnsigned]
  | cons p rest ih =>
    rcases p with ⟨n, E, O⟩
    have hpt := cross_layer_le_unsigned E O
    have hmul : (n : Int) * (((E : Int) - (O : Int)) * ((E : Int) - (O : Int)))
              ≤ (n : Int) * (((E : Int) + (O : Int)) * ((E : Int) + (O : Int))) :=
      Int.mul_le_mul_of_nonneg_left hpt (by omega)
    simp [weightedSigned, weightedUnsigned]
    omega

end MicaDyadic27

#print axioms MicaDyadic27.cauchy_schwarz_blocks
#print axioms MicaDyadic27.dyadic_block_quasi_rh_obstruction
#print axioms MicaDyadic27.odd_shift_sibling_vanishes
#print axioms MicaDyadic27.cross_layer_gap_eq
#print axioms MicaDyadic27.cross_layer_le_unsigned
#print axioms MicaDyadic27.singleton_isolate_no_cancel
#print axioms MicaDyadic27.same_parity_isolate_no_cancel
#print axioms MicaDyadic27.mixed_parity_strict_cancel
#print axioms MicaDyadic27.weighted_signed_le_unsigned
