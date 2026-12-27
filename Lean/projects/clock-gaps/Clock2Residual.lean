import Init

namespace MicaClock2

def xOf (h : Nat) : Nat := (h * h + 2) / 3

theorem six_x_bounds (h : Nat) :
    2 * (h * h) ≤ 6 * xOf h ∧ 6 * xOf h ≤ 2 * (h * h) + 4 := by
  unfold xOf
  omega

theorem clock_ge_two (h d e : Nat) (hd : 0 < d) (hde : d < e) (he : e ≤ h) :
    2 ≤ 6 * xOf h / (d * e) := by
  have hepos : 0 < e := Nat.lt_trans hd hde
  have hpos : 0 < d * e := Nat.mul_pos hd hepos
  have hdle : d ≤ h := Nat.le_trans (Nat.le_of_lt hde) he
  have hde_le : d * e ≤ h * h := Nat.mul_le_mul hdle he
  have hxb := (six_x_bounds h).1
  have hmul : 2 * (d * e) ≤ 6 * xOf h := by omega
  exact (Nat.le_div_iff_mul_le hpos).2 hmul

theorem above_sqrt_two_thirds_clock_eq_two (h d e : Nat)
    (hd0 : 0 < d) (hde : d < e) (he : e ≤ h)
    (hbound : 2 * (h * h) + 4 < 3 * (d * d)) :
    6 * xOf h / (d * e) = 2 := by
  have hge : 2 ≤ 6 * xOf h / (d * e) := clock_ge_two h d e hd0 hde he
  have hepos : 0 < e := Nat.lt_trans hd0 hde
  have hpos : 0 < d * e := Nat.mul_pos hd0 hepos
  have hdd : d * d < d * e := Nat.mul_lt_mul_of_pos_left hde hd0
  have hxb := (six_x_bounds h).2
  have hlt_mul : 6 * xOf h < 3 * (d * e) := by omega
  have hlt : 6 * xOf h / (d * e) < 3 := (Nat.div_lt_iff_lt_mul hpos).2 hlt_mul
  omega

theorem common_row_bound (K d : Nat) (hK : 10 ≤ K) (hd : 9 * K ≤ 10 * d) :
    2 * (K * K) + 4 < 3 * (d * d) := by
  have hsq : (9 * K) * (9 * K) ≤ (10 * d) * (10 * d) := Nat.mul_le_mul hd hd
  have h1 : (9 * K) * (9 * K) = 81 * (K * K) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm K 9 K, ← Nat.mul_assoc]
  have h2 : (10 * d) * (10 * d) = 100 * (d * d) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm d 10 d, ← Nat.mul_assoc]
  have hKK : 100 ≤ K * K := Nat.mul_le_mul hK hK
  omega

theorem common_row_clock_eq_two_K (K d e : Nat)
    (hK : 10 ≤ K) (hd : 9 * K ≤ 10 * d) (hde : d < e) (he : e ≤ K) :
    6 * xOf K / (d * e) = 2 := by
  have hd0 : 0 < d := by omega
  exact above_sqrt_two_thirds_clock_eq_two K d e hd0 hde he (common_row_bound K d hK hd)

theorem common_row_clock_eq_two_H (H K d e : Nat)
    (hK : 10 ≤ K) (hHK : H < K) (hd : 9 * K ≤ 10 * d) (hde : d < e) (he : e ≤ H) :
    6 * xOf H / (d * e) = 2 := by
  have hd0 : 0 < d := by omega
  have hHH : H * H ≤ K * K := Nat.mul_le_mul (Nat.le_of_lt hHK) (Nat.le_of_lt hHK)
  have hcb := common_row_bound K d hK hd
  have hbound : 2 * (H * H) + 4 < 3 * (d * d) := by omega
  exact above_sqrt_two_thirds_clock_eq_two H d e hd0 hde he hbound

theorem clock_eq_three_criterion (K d e : Nat)
    (hpos : 0 < d * e)
    (h1 : 3 * (d * e) ≤ 2 * (K * K))
    (h2 : 2 * (K * K) + 4 < 4 * (d * e)) :
    6 * xOf K / (d * e) = 3 := by
  have hxb := six_x_bounds K
  have hge : 3 ≤ 6 * xOf K / (d * e) :=
    (Nat.le_div_iff_mul_le hpos).2 (by omega)
  have hlt : 6 * xOf K / (d * e) < 4 :=
    (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
  omega

theorem migration_2_to_3 (H K d e : Nat)
    (hd : 0 < d) (hde : d < e) (he : e ≤ H)
    (hH : 2 * (H * H) + 4 < 3 * (d * e))
    (hK1 : 3 * (d * e) ≤ 2 * (K * K))
    (hK2 : 2 * (K * K) + 4 < 4 * (d * e)) :
    6 * xOf H / (d * e) = 2 ∧ 6 * xOf K / (d * e) = 3 := by
  have hepos : 0 < e := Nat.lt_trans hd hde
  have hpos : 0 < d * e := Nat.mul_pos hd hepos
  have hHge : 2 ≤ 6 * xOf H / (d * e) := clock_ge_two H d e hd hde he
  have hHxb := (six_x_bounds H).2
  have hHlt : 6 * xOf H / (d * e) < 3 :=
    (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
  exact ⟨by omega, clock_eq_three_criterion K d e hpos hK1 hK2⟩

theorem common_delta_annihilation (vH T : Int) :
    ((vH + T) - vH) - T = 0 := by
  omega

def sumSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSq xs

theorem sumSq_append (xs ys : List Int) :
    sumSq (xs ++ ys) = sumSq xs + sumSq ys := by
  induction xs with
  | nil => simp [sumSq]
  | cons x xs ih =>
    simp [sumSq, ih]
    omega

theorem sumSq_replicate (n : Nat) (T : Int) :
    sumSq (List.replicate n T) = (n : Int) * (T * T) := by
  induction n with
  | zero => simp [sumSq]
  | succ k ih =>
    simp [List.replicate_succ, sumSq, ih, Int.natCast_succ, Int.add_mul]
    omega

theorem energy_split_common_sub (n : Nat) (T : Int) (rest : List Int) :
    sumSq (List.replicate n T ++ rest) = (n : Int) * (T * T) + sumSq rest := by
  rw [sumSq_append, sumSq_replicate]

def sumSqNat : Nat → Nat
  | 0 => 0
  | n + 1 => n * n + sumSqNat n

theorem six_mul_sumSqNat (m : Nat) :
    6 * sumSqNat (m + 1) = m * (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have hstep : sumSqNat (k + 2) = (k + 1) * (k + 1) + sumSqNat (k + 1) := rfl
    rw [hstep, Nat.mul_add, ih]
    grind

theorem arrival_cubic_lower_bound (m : Nat) :
    2 * (m * m * m) ≤ 6 * sumSqNat (m + 1) := by
  rw [six_mul_sumSqNat]
  have h1 : m * (m + 1) * (2 * m + 1) = 2 * (m * m * m) + 3 * (m * m) + m := by
    grind
  omega

def sumSqListNat : List Nat → Nat
  | [] => 0
  | x :: xs => x * x + sumSqListNat xs

theorem positive_uniform_row_lower_bound (xs : List Nat) (c : Nat)
    (h : ∀ x, x ∈ xs → c ≤ x) :
    xs.length * (c * c) ≤ sumSqListNat xs := by
  induction xs with
  | nil => simp [sumSqListNat]
  | cons x xs ih =>
    have hx : c ≤ x := h x (List.mem_cons_self)
    have hsq : c * c ≤ x * x := Nat.mul_le_mul hx hx
    have htail : xs.length * (c * c) ≤ sumSqListNat xs :=
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [sumSqListNat, Nat.add_mul]
    omega

theorem concrete_migration_19_20 :
    6 * xOf 19 / (13 * 17) = 3 ∧
    6 * xOf 19 / (13 * 19) = 2 ∧
    6 * xOf 20 / (13 * 19) = 3 := by
  decide

end MicaClock2

#print axioms MicaClock2.six_x_bounds
#print axioms MicaClock2.clock_ge_two
#print axioms MicaClock2.above_sqrt_two_thirds_clock_eq_two
#print axioms MicaClock2.common_row_clock_eq_two_K
#print axioms MicaClock2.common_row_clock_eq_two_H
#print axioms MicaClock2.clock_eq_three_criterion
#print axioms MicaClock2.migration_2_to_3
#print axioms MicaClock2.common_delta_annihilation
#print axioms MicaClock2.energy_split_common_sub
#print axioms MicaClock2.six_mul_sumSqNat
#print axioms MicaClock2.arrival_cubic_lower_bound
#print axioms MicaClock2.positive_uniform_row_lower_bound
#print axioms MicaClock2.concrete_migration_19_20
