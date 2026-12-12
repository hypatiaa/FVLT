import Mathlib

namespace FVLT.ClippedFaces720720

open Finset

abbrev Vertex := Fin 16

/-- The bit positions are the prime axes 5, 7, 11, and 13. The coprime-six
band fixes the 2 and 3 axes to zero. -/
def divisor : Vertex → ℕ :=
  ![1, 5, 7, 35, 11, 55, 77, 385, 13, 65, 91, 455, 143, 715, 1001, 5005]

def degree : Vertex → ℕ := ![0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4]

def active (X m : ℕ) (v : Vertex) : Prop :=
  X / 2 < m * divisor v ∧ m * divisor v ≤ X

theorem degree_separates_by_two :
    ∀ u v : Vertex, degree u < degree v → 2 * divisor u ≤ divisor v := by
  decide

/-- A real dyadic clipping window can meet just one degree layer at a
fixed cofactor, independently of the size of the cutoff. -/
theorem active_same_degree {X m : ℕ} {u v : Vertex}
    (hu : active X m u) (hv : active X m v) : degree u = degree v := by
  have exclude (a b : Vertex) (ha : active X m a) (hb : active X m b)
      (hdeg : degree a < degree b) : False := by
    have h := Nat.mul_le_mul_left m (degree_separates_by_two a b hdeg)
    rw [← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc] at h
    unfold active at ha hb
    omega
  exact le_antisymm (le_of_not_gt (exclude v u hv hu)) (le_of_not_gt (exclude u v hu hv))

/-- On any clipped face the parity weights are all equal. Consequently
taking an absolute value for each core spends its entire surviving mass. -/
theorem abs_face_sum_eq_card {X m : ℕ} (S : Finset Vertex)
    (h : ∀ v ∈ S, active X m v) :
    |∑ v ∈ S, (-1 : ℤ) ^ degree v| = (S.card : ℤ) := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨a, ha⟩ := hS
    calc
      _ = |∑ _v ∈ S, (-1 : ℤ) ^ degree a| := by
        congr 1
        exact sum_congr rfl (fun v hv => by rw [active_same_degree (h v hv) (h a ha)])
      _ = _ := by simp [abs_mul, abs_pow]
  · simp [not_nonempty_iff_eq_empty.mp hS]

theorem divisor_dvd_wheel : ∀ v : Vertex, divisor v ∣ 5005 := by decide

theorem divisor_moebius :
    ∀ v : Vertex, ArithmeticFunction.moebius (divisor v) = (-1 : ℤ)^degree v := by
  have h5 := ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 5)
  have h7 := ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 7)
  have h11 := ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 11)
  have h13 := ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 13)
  have h35 : ArithmeticFunction.moebius 35 = (-1 : ℤ)^2 := by
    change ArithmeticFunction.moebius (5 * 7) = _
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (by decide : Nat.Coprime 5 7), h5, h7]
    norm_num
  have h55 : ArithmeticFunction.moebius 55 = (-1 : ℤ)^2 := by
    change ArithmeticFunction.moebius (5 * 11) = _
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (by decide : Nat.Coprime 5 11), h5, h11]
    norm_num
  have h77 : ArithmeticFunction.moebius 77 = (-1 : ℤ)^2 := by
    change ArithmeticFunction.moebius (7 * 11) = _
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (by decide : Nat.Coprime 7 11), h7, h11]
    norm_num
  have h385 : ArithmeticFunction.moebius 385 = (-1 : ℤ)^3 := by
    change ArithmeticFunction.moebius (35 * 11) = _
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (by decide : Nat.Coprime 35 11), h35, h11]
    norm_num
  have h65 : ArithmeticFunction.moebius 65 = (-1 : ℤ)^2 := by
    change ArithmeticFunction.moebius (5 * 13) = _
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (by decide : Nat.Coprime 5 13), h5, h13]
    norm_num
  have h91 : ArithmeticFunction.moebius 91 = (-1 : ℤ)^2 := by
    change ArithmeticFunction.moebius (7 * 13) = _
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (by decide : Nat.Coprime 7 13), h7, h13]
    norm_num
  have h455 : ArithmeticFunction.moebius 455 = (-1 : ℤ)^3 := by
    change ArithmeticFunction.moebius (35 * 13) = _
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (by decide : Nat.Coprime 35 13), h35, h13]
    norm_num
  have h143 : ArithmeticFunction.moebius 143 = (-1 : ℤ)^2 := by
    change ArithmeticFunction.moebius (11 * 13) = _
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (by decide : Nat.Coprime 11 13), h11, h13]
    norm_num
  have h715 : ArithmeticFunction.moebius 715 = (-1 : ℤ)^3 := by
    change ArithmeticFunction.moebius (55 * 13) = _
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (by decide : Nat.Coprime 55 13), h55, h13]
    norm_num
  have h1001 : ArithmeticFunction.moebius 1001 = (-1 : ℤ)^3 := by
    change ArithmeticFunction.moebius (77 * 13) = _
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (by decide : Nat.Coprime 77 13), h77, h13]
    norm_num
  have h5005 : ArithmeticFunction.moebius 5005 = (-1 : ℤ)^4 := by
    change ArithmeticFunction.moebius (385 * 13) = _
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (by decide : Nat.Coprime 385 13), h385, h13]
    norm_num
  intro v
  fin_cases v
  · exact ArithmeticFunction.moebius_apply_one
  · exact h5
  · exact h7
  · exact h35
  · exact h11
  · exact h55
  · exact h77
  · exact h385
  · exact h13
  · exact h65
  · exact h91
  · exact h455
  · exact h143
  · exact h715
  · exact h1001
  · exact h5005

/-- Taking absolute values before summing coprime squarefree cores counts
every active denominator on this fixed wheel. -/
theorem abs_moebius_face_eq_card {X m : ℕ} (S : Finset Vertex) (hm : m.Coprime 5005)
    (hm' : ArithmeticFunction.moebius m ≠ 0) (h : ∀ v ∈ S, active X m v) :
    |∑ v ∈ S, ArithmeticFunction.moebius (m * divisor v)| = (S.card : ℤ) := by
  have hx (v : Vertex) : ArithmeticFunction.moebius (m * divisor v) =
      ArithmeticFunction.moebius m * (-1 : ℤ)^degree v := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (Nat.Coprime.coprime_dvd_right (divisor_dvd_wheel v) hm), divisor_moebius]
  have hsign : |ArithmeticFunction.moebius m| = 1 := by
    rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp hm' with h1 | h1 <;> simp [h1]
  simp_rw [hx]
  rw [← mul_sum, abs_mul, hsign, one_mul, abs_face_sum_eq_card S h]

#print axioms degree_separates_by_two
#print axioms active_same_degree
#print axioms abs_face_sum_eq_card
#print axioms abs_moebius_face_eq_card

end FVLT.ClippedFaces720720
