import Init

namespace MicaD44

/-! ### 1. Exact Vertical-Shift Identity: (sum v_q)^2 = sum v_q^2 + 2 * sum_{q1 < q2} v_{q1} * v_{q2} -/

def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

def sumSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSq xs

def sumUpperPairs : List Int → Int
  | [] => 0
  | x :: xs => x * sumList xs + sumUpperPairs xs

theorem vertical_shift_identity :
    ∀ vs : List Int, sumList vs * sumList vs = sumSq vs + 2 * sumUpperPairs vs
  | [] => rfl
  | x :: xs => by
    have ih := vertical_shift_identity xs
    simp only [sumList, sumSq, sumUpperPairs]
    grind

/-! ### 2. Exact Parity Partition of Off_al: Even d + Odd d -/

theorem parity_vertical_partition (Vev Vod U : Int) :
    (Vev + Vod) * (Vev + Vod) - U =
      (Vev * Vev + Vod * Vod - U) + 2 * Vev * Vod := by
  grind

/-! ### 3. Reduced Shift v - u = d * L Corresponds to Physical Block Difference m_v - m_u = g * d -/

theorem reduced_to_physical_block_diff (g u v mv mu d L r : Int)
    (hL : 0 < L)
    (hv : g * v = mv * L + r) (hu : g * u = mu * L + r)
    (hshift : v - u = d * L) :
    mv - mu = g * d := by
  have h1 : (mv - mu) * L = g * (v - u) := by grind
  have h2 : (mv - mu) * L = (g * d) * L := by
    rw [h1, hshift]; grind
  exact Int.eq_of_mul_eq_mul_right (by omega) h2

/-! ### 4. Valid Transfer from Windowed CS Bound to Markov Exception Cap -/

theorem cs_window_transfer_to_markov (E2 B_CS B_H B : Int) (cnt G : Nat)
    (hB : 0 < B)
    (hMark : (cnt : Int) * (B * B) ≤ E2)
    (h1 : E2 ≤ B_CS) (h2 : B_CS ≤ B_H) (h3 : B_H ≤ (G : Int) * (B * B)) :
    cnt ≤ G := by
  have hBB : 0 < B * B := Int.mul_pos hB hB
  have hle : (cnt : Int) * (B * B) ≤ (G : Int) * (B * B) := by omega
  by_cases h : cnt ≤ G
  · exact h
  · exfalso
    have hgt : (G : Int) < (cnt : Int) := by omega
    have hmul : (G : Int) * (B * B) < (cnt : Int) * (B * B) :=
      Int.mul_lt_mul_of_pos_right hgt hBB
    omega

end MicaD44

#print axioms MicaD44.vertical_shift_identity
#print axioms MicaD44.parity_vertical_partition
#print axioms MicaD44.reduced_to_physical_block_diff
#print axioms MicaD44.cs_window_transfer_to_markov
