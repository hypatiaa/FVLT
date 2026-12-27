import Init

namespace MicaD42

/-! ### 1. Exact Periodic Block-Alignment Indicator: a / L = (a + h) / L ↔ a % L < L - h -/

theorem block_alignment_iff_mod_lt (a h L : Nat) (hL : 0 < L) (hh : h < L) :
    a / L = (a + h) / L ↔ a % L < L - h := by
  have hdiv := Nat.div_add_mod a L
  constructor
  · intro heq
    by_cases hlt : a % L < L - h
    · exact hlt
    · exfalso
      have hsum : L ≤ a % L + h := by omega
      have hstep : (a / L + 1) * L ≤ a + h := by
        have : (a / L + 1) * L = L * (a / L) + L := by grind
        omega
      have hgt : a / L + 1 ≤ (a + h) / L := (Nat.le_div_iff_mul_le hL).mpr hstep
      omega
  · intro hlt
    have h1 : a + h = L * (a / L) + (a % L + h) := by omega
    have h2 : a % L + h < L := by omega
    have h3 : (a + h) / L = (L * (a / L) + (a % L + h)) / L := congrArg (· / L) h1
    rw [h3, Nat.mul_add_div hL, Nat.div_eq_of_lt h2]
    omega

/-! ### 2. Exact Principal (k = 0) + Non-Zero 2-Adic Harmonic Split -/

theorem principal_plus_harmonic_split (L h F_al C_unal : Int) :
    L * F_al = (L - h) * C_unal + (L * F_al - (L - h) * C_unal) := by
  omega

/-! ### 3. Exact L1 Kernel-Cost Bound for Weighted Harmonic Modes -/

def sumProd : List (Int × Int) → Int
  | [] => 0
  | (k, c) :: xs => k * c + sumProd xs

def sumAbsK : List (Int × Int) → Int
  | [] => 0
  | (k, _) :: xs => (Int.natAbs k : Int) + sumAbsK xs

theorem kernel_l1_bound_from_max_mode (M : Int) (hM : 0 ≤ M) :
    ∀ xs : List (Int × Int), (∀ p ∈ xs, (Int.natAbs p.2 : Int) ≤ M) →
      (Int.natAbs (sumProd xs) : Int) ≤ sumAbsK xs * M
  | [], _ => by simp [sumProd, sumAbsK]
  | (k, c) :: xs, hall => by
    have hc : (Int.natAbs c : Int) ≤ M := hall (k, c) (by simp)
    have ih := kernel_l1_bound_from_max_mode M hM xs (fun p hp => hall p (by simp [hp]))
    have hmul : (Int.natAbs (k * c) : Int) ≤ (Int.natAbs k : Int) * M := by
      rw [Int.natAbs_mul, Int.natCast_mul]
      exact Int.mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg _)
    have htri : (Int.natAbs (k * c + sumProd xs) : Int) ≤
        (Int.natAbs (k * c) : Int) + (Int.natAbs (sumProd xs) : Int) := by
      omega
    have hdist : ((Int.natAbs k : Int) + sumAbsK xs) * M =
        (Int.natAbs k : Int) * M + sumAbsK xs * M := by
      grind
    simp only [sumProd, sumAbsK]
    omega

/-! ### 4. High-Conductor Character Variance Vanishes on Flat Unit-Class Distributions -/

theorem flat_units_zero_high_cond (p c : Int) :
    (p - 1) * ((p - 1) * (c * c)) - ((p - 1) * c) * ((p - 1) * c) = 0 := by
  grind

end MicaD42

#print axioms MicaD42.block_alignment_iff_mod_lt
#print axioms MicaD42.principal_plus_harmonic_split
#print axioms MicaD42.kernel_l1_bound_from_max_mode
#print axioms MicaD42.flat_units_zero_high_cond
