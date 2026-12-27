import Init

namespace MicaSurvivors

def xOf (K : Nat) : Nat := (K * K + 2) / 3

/-! ### Part 1: Question (1) Energy-Change Classification & Non-Uniformity -/

theorem energy_change_eq (B ST : Int) :
    (B + ST) * (B + ST) - B * B = ST * (2 * B + ST) := by
  simp [Int.add_mul, Int.mul_add, Int.two_mul]
  rw [Int.mul_comm ST B]
  omega

theorem strict_offset_iff (B ST : Int) :
    (B + ST) * (B + ST) < B * B ↔ ST * (2 * B + ST) < 0 := by
  have h := energy_change_eq B ST
  omega

theorem reinforcement_increases_energy (B ST : Int) (h : 0 < B * ST) :
    B * B < (B + ST) * (B + ST) := by
  have hsq : 0 ≤ ST * ST := by
    have hna : ((ST.natAbs * ST.natAbs : Nat) : Int) = ST * ST := by
      rw [Int.natCast_mul, Int.natAbs_mul_self']
    omega
  have heq : (B + ST) * (B + ST) - B * B = 2 * (B * ST) + ST * ST := by
    simp [Int.add_mul, Int.mul_add, Int.two_mul]
    rw [Int.mul_comm ST B]
    omega
  omega

theorem overshoot_fails_offset (B ST : Int)
    (h2 : 2 * B.natAbs ≤ ST.natAbs) :
    B * B ≤ (B + ST) * (B + ST) := by
  have hna : B.natAbs ≤ (B + ST).natAbs := by omega
  have hsq : B.natAbs * B.natAbs ≤ (B + ST).natAbs * (B + ST).natAbs :=
    Nat.mul_le_mul hna hna
  have hb : ((B.natAbs * B.natAbs : Nat) : Int) = B * B := by
    rw [Int.natCast_mul, Int.natAbs_mul_self']
  have hs : (((B + ST).natAbs * (B + ST).natAbs : Nat) : Int) = (B + ST) * (B + ST) := by
    rw [Int.natCast_mul, Int.natAbs_mul_self']
  omega

theorem strict_overshoot_increases_energy (B ST : Int)
    (h2 : 2 * B.natAbs < ST.natAbs) :
    B * B < (B + ST) * (B + ST) := by
  have hna : B.natAbs < (B + ST).natAbs := by omega
  have hsq : B.natAbs * B.natAbs < (B + ST).natAbs * (B + ST).natAbs :=
    Nat.mul_lt_mul_of_lt_of_lt hna hna
  have hb : ((B.natAbs * B.natAbs : Nat) : Int) = B * B := by
    rw [Int.natCast_mul, Int.natAbs_mul_self']
  have hs : (((B + ST).natAbs * (B + ST).natAbs : Nat) : Int) = (B + ST) * (B + ST) := by
    rw [Int.natCast_mul, Int.natAbs_mul_self']
  omega

theorem greedy_unmatched_ge_signed (P Q T : Nat) (ST : Int) (hST : ST.natAbs ≤ T) :
    ((Q : Int) - (P : Int) + ST).natAbs ≤ T + ((Q : Int) - (P : Int)).natAbs := by
  omega

/-! ### Part 2: Question (2) Clock-3 Ratio Bound & Exact Signed-Floor Obstruction -/

theorem clock3_ratio_lt_five (K d e1 e2 : Nat)
    (hd : 0 < d) (he1 : 0 < e1) (he2 : 0 < e2)
    (h1 : 6 * xOf K / (d * e1) = 3)
    (h2 : 6 * xOf K / (d * e2) = 3) :
    3 * e2 < 4 * e1 ∧ e2 < 5 * e1 := by
  have hp1 : 0 < d * e1 := Nat.mul_pos hd he1
  have hp2 : 0 < d * e2 := Nat.mul_pos hd he2
  have hlt1 : 6 * xOf K < 4 * (d * e1) :=
    (Nat.div_lt_iff_lt_mul hp1).1 (by omega)
  have hle2 : 3 * (d * e2) ≤ 6 * xOf K :=
    (Nat.le_div_iff_mul_le hp2).1 (by omega)
  have hmul : d * (3 * e2) < d * (4 * e1) := by
    have a1 : d * (3 * e2) = 3 * (d * e2) := by rw [Nat.mul_left_comm]
    have a2 : d * (4 * e1) = 4 * (d * e1) := by rw [Nat.mul_left_comm]
    omega
  have h34 : 3 * e2 < 4 * e1 := Nat.lt_of_mul_lt_mul_left hmul
  exact ⟨h34, by omega⟩

theorem no_prime_divides_semiprime_in_clock3 (K d r p q : Nat)
    (hd : 0 < d) (hr : 0 < r) (hp : 5 ≤ p) (hq : 5 ≤ q)
    (h1 : 6 * xOf K / (d * r) = 3)
    (h2 : 6 * xOf K / (d * (p * q)) = 3) :
    r ≠ p ∧ r ≠ q := by
  have hpq : 0 < p * q := Nat.mul_pos (by omega) (by omega)
  have hlt : p * q < 5 * r := (clock3_ratio_lt_five K d r (p * q) hd hr hpq h1 h2).2
  constructor
  · intro heq
    subst heq
    have hge : 5 * r ≤ r * q := by
      have : r * 5 ≤ r * q := Nat.mul_le_mul_left r hq
      rw [Nat.mul_comm] at this
      exact this
    omega
  · intro heq
    subst heq
    have hge : 5 * r ≤ p * r := Nat.mul_le_mul_right r hp
    omega

theorem legal_exchange_preserves_sum (Np Nn m : Nat) (hm1 : m ≤ Np) (hm2 : m ≤ Nn) :
    ((Np - m : Nat) : Int) - ((Nn - m : Nat) : Int) = (Np : Int) - (Nn : Int) := by
  omega

theorem matching_unmatched_ge_signed (Np Nn m : Nat) (hm1 : m ≤ Np) (hm2 : m ≤ Nn) :
    ((Np : Int) - (Nn : Int)).natAbs ≤ (Np - m) + (Nn - m) := by
  omega

def weightedSignedFloor : List (Nat × Nat × Nat × Nat) → Nat
  | [] => 0
  | (n, Np, Nn, _) :: rest =>
      let s := ((Np : Int) - (Nn : Int)).natAbs
      n * (s * s) + weightedSignedFloor rest

def weightedUnmatchedMass : List (Nat × Nat × Nat × Nat) → Nat
  | [] => 0
  | (n, Np, Nn, m) :: rest =>
      let u := (Np - m) + (Nn - m)
      n * (u * u) + weightedUnmatchedMass rest

theorem weighted_unmatched_mass_ge_signed_floor (packets : List (Nat × Nat × Nat × Nat))
    (h : ∀ p, p ∈ packets → p.2.2.2 ≤ p.2.1 ∧ p.2.2.2 ≤ p.2.2.1) :
    weightedSignedFloor packets ≤ weightedUnmatchedMass packets := by
  induction packets with
  | nil => simp [weightedSignedFloor, weightedUnmatchedMass]
  | cons p rest ih =>
    rcases p with ⟨n, Np, Nn, m⟩
    have hp := h (n, Np, Nn, m) List.mem_cons_self
    have hle : ((Np : Int) - (Nn : Int)).natAbs ≤ (Np - m) + (Nn - m) :=
      matching_unmatched_ge_signed Np Nn m hp.1 hp.2
    have hsq : ((Np : Int) - (Nn : Int)).natAbs * ((Np : Int) - (Nn : Int)).natAbs
             ≤ ((Np - m) + (Nn - m)) * ((Np - m) + (Nn - m)) :=
      Nat.mul_le_mul hle hle
    have hterm : n * (((Np : Int) - (Nn : Int)).natAbs * ((Np : Int) - (Nn : Int)).natAbs)
               ≤ n * (((Np - m) + (Nn - m)) * ((Np - m) + (Nn - m))) :=
      Nat.mul_le_mul_left n hsq
    have hrest : weightedSignedFloor rest ≤ weightedUnmatchedMass rest :=
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp [weightedSignedFloor, weightedUnmatchedMass]
    omega

/-! ### Part 3: Concrete Verified Witnesses (0 axioms) -/

theorem witnesses_q1_q2 :
    ((-1 : Int) * (-4) > 0 ∧ ((-1 : Int) + (-4)) * ((-1) + (-4)) - (-1) * (-1) = 24) ∧
    ((1 : Int) * (-4) < 0 ∧ ((1 : Int) + (-4)) * ((1) + (-4)) - (1) * (1) = 8) ∧
    (xOf 64000 = 1365333334 ∧ 2 * xOf 64000 / 52231 = 52280) := by
  decide

end MicaSurvivors

#print axioms MicaSurvivors.energy_change_eq
#print axioms MicaSurvivors.strict_offset_iff
#print axioms MicaSurvivors.reinforcement_increases_energy
#print axioms MicaSurvivors.overshoot_fails_offset
#print axioms MicaSurvivors.strict_overshoot_increases_energy
#print axioms MicaSurvivors.greedy_unmatched_ge_signed
#print axioms MicaSurvivors.clock3_ratio_lt_five
#print axioms MicaSurvivors.no_prime_divides_semiprime_in_clock3
#print axioms MicaSurvivors.legal_exchange_preserves_sum
#print axioms MicaSurvivors.matching_unmatched_ge_signed
#print axioms MicaSurvivors.weighted_unmatched_mass_ge_signed_floor
#print axioms MicaSurvivors.witnesses_q1_q2
