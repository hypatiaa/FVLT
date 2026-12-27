import Init

namespace MicaSmallGcd27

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

theorem sumSqInt_nonneg (bs : List Int) : 0 ≤ sumSqInt bs := by
  induction bs with
  | nil => simp [sumSqInt]
  | cons b rest ih =>
    have hb := sq_nonneg_int b
    simp [sumSqInt]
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

/-- Even a ONE-SIDED upper bound C <= C_ub, combined with signedReduction (S2 = D + C + R_tail)
    and Cauchy-Schwarz, forces (M6(2Y)-M6(Y))^2 <= M * (D + C_ub + T_ub). -/
theorem one_sided_small_gcd_forces_mertens_bound
    (M : Nat) (bs : List Int) (D C R_tail C_ub T_ub : Int)
    (hlen : bs.length = M)
    (hsplit : sumSqInt bs = D + C + R_tail)
    (hC : C ≤ C_ub)
    (hT : R_tail ≤ T_ub) :
    sumInt bs * sumInt bs ≤ (M : Int) * (D + C_ub + T_ub) := by
  have hcs := cauchy_schwarz_blocks bs
  rw [hlen, hsplit] at hcs
  have hle : D + C + R_tail ≤ D + C_ub + T_ub := by omega
  have hmul : (M : Int) * (D + C + R_tail) ≤ (M : Int) * (D + C_ub + T_ub) :=
    Int.mul_le_mul_of_nonneg_left hle (by omega)
  omega

/-- By contrast, a one-sided LOWER bound C >= -(D + R_tail) holds unconditionally from S2 >= 0. -/
theorem unconditional_small_gcd_lower_bound
    (bs : List Int) (D C R_tail : Int)
    (hsplit : sumSqInt bs = D + C + R_tail) :
    -(D + R_tail) ≤ C := by
  have hnn := sumSqInt_nonneg bs
  omega

/-- Exact arithmetic: if gcd(a, 6) = 1 then gcd(a, c) is not divisible by 2 or 3. -/
theorem gcd_not_dvd_two_three (a c : Nat) (ha : Nat.gcd a 6 = 1) :
    ¬ (2 ∣ Nat.gcd a c) ∧ ¬ (3 ∣ Nat.gcd a c) := by
  constructor
  · intro h2
    have h2a : 2 ∣ a := Nat.dvd_trans h2 (Nat.gcd_dvd_left a c)
    have h2g : 2 ∣ Nat.gcd a 6 := Nat.dvd_gcd h2a (by decide)
    rw [ha] at h2g
    exact absurd (Nat.le_of_dvd (by decide) h2g) (by decide)
  · intro h3
    have h3a : 3 ∣ a := Nat.dvd_trans h3 (Nat.gcd_dvd_left a c)
    have h3g : 3 ∣ Nat.gcd a 6 := Nat.dvd_gcd h3a (by decide)
    rw [ha] at h3g
    exact absurd (Nat.le_of_dvd (by decide) h3g) (by decide)

/-- Explains why P_mid = C_mid = 0 identically for j=3 (G=2) and j=4 (G=4). -/
theorem no_mid_gcd_below_five (a c : Nat) (ha : Nat.gcd a 6 = 1) (hle : Nat.gcd a c ≤ 4) :
    Nat.gcd a c = 1 := by
  have hpos : 0 < Nat.gcd a c := by
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0] at ha
      simp at ha
    exact Nat.gcd_pos_of_pos_left c (Nat.pos_of_ne_zero ha0)
  have ⟨h2, h3⟩ := gcd_not_dvd_two_three a c ha
  have hcases : Nat.gcd a c = 1 ∨ Nat.gcd a c = 2 ∨ Nat.gcd a c = 3 ∨ Nat.gcd a c = 4 := by omega
  rcases hcases with h | h | h | h
  · exact h
  · exfalso; apply h2; rw [h]; exact Nat.dvd_refl 2
  · exfalso; apply h3; rw [h]; exact Nat.dvd_refl 3
  · exfalso; apply h2; rw [h]; decide

/-- Explains why P_tail = 0 identically at j=3 (L=8, G=2): every coprime-6 pair with c - a < 8 has gcd(a,c) = 1. -/
theorem no_coprime6_gcd_gt1_in_block8 (a c : Nat)
    (ha : Nat.gcd a 6 = 1) (hc : Nat.gcd c 6 = 1)
    (hlt : a < c) (hdiff : c - a < 8) :
    Nat.gcd a c = 1 := by
  have h2a : ¬ (2 ∣ a) := by
    intro hd
    have hg : 2 ∣ Nat.gcd a 6 := Nat.dvd_gcd hd (by decide)
    rw [ha] at hg
    exact absurd (Nat.le_of_dvd (by decide) hg) (by decide)
  have h2c : ¬ (2 ∣ c) := by
    intro hd
    have hg : 2 ∣ Nat.gcd c 6 := Nat.dvd_gcd hd (by decide)
    rw [hc] at hg
    exact absurd (Nat.le_of_dvd (by decide) hg) (by decide)
  have hdvd : Nat.gcd a c ∣ c - a :=
    Nat.dvd_sub (Nat.gcd_dvd_right a c) (Nat.gcd_dvd_left a c)
  have hle7 : Nat.gcd a c ≤ c - a := Nat.le_of_dvd (by omega) hdvd
  have hdeven : (c - a) % 2 = 0 := by omega
  have ⟨h2g, h3g⟩ := gcd_not_dvd_two_three a c ha
  have hpos : 0 < Nat.gcd a c := by
    have ha0 : a ≠ 0 := by
      intro h0; rw [h0] at ha; simp at ha
    exact Nat.gcd_pos_of_pos_left c (Nat.pos_of_ne_zero ha0)
  have hdiff_cases : c - a = 2 ∨ c - a = 4 ∨ c - a = 6 := by omega
  rcases hdiff_cases with hd2 | hd4 | hd6
  · rw [hd2] at hdvd hle7
    exact no_mid_gcd_below_five a c ha (by omega)
  · rw [hd4] at hdvd hle7
    exact no_mid_gcd_below_five a c ha (by omega)
  · rw [hd6] at hdvd hle7
    have hg_cases : Nat.gcd a c ≤ 4 ∨ Nat.gcd a c = 5 ∨ Nat.gcd a c = 6 := by omega
    rcases hg_cases with hle4 | h5 | h6
    · exact no_mid_gcd_below_five a c ha hle4
    · exfalso; rw [h5] at hdvd; exact absurd hdvd (by decide)
    · exfalso; apply h2g; rw [h6]; decide

end MicaSmallGcd27

#print axioms MicaSmallGcd27.cauchy_schwarz_blocks
#print axioms MicaSmallGcd27.one_sided_small_gcd_forces_mertens_bound
#print axioms MicaSmallGcd27.unconditional_small_gcd_lower_bound
#print axioms MicaSmallGcd27.no_mid_gcd_below_five
#print axioms MicaSmallGcd27.no_coprime6_gcd_gt1_in_block8
