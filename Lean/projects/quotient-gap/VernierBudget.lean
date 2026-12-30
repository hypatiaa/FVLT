import Mathlib

namespace VernierBudget
open Finset ArithmeticFunction

def phase (a b : ℤ) : ℤ := a^2 - a*b + b^2

theorem phaseSplit (a b : ℤ) :
    (a+b)^2 = 4 * phase a b - 3 * (a-b)^2 := by
  unfold phase
  ring

theorem totalSplit (s : Finset ℕ) (a b : ℕ → ℤ) :
    (∑ i ∈ s, (a i+b i)^2) =
      4 * (∑ i ∈ s, phase (a i) (b i)) - 3 * (∑ i ∈ s, (a i-b i)^2) := by
  simp_rw [phaseSplit]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum]

theorem exactTest (s : Finset ℕ) (a b : ℕ → ℤ) (D X : ℤ)
    (h : (∑ i ∈ s, (a i+b i)^2) = D + X) :
    X ≤ 2*D ↔ 4 * (∑ i ∈ s, phase (a i) (b i)) ≤
      3 * (D + ∑ i ∈ s, (a i-b i)^2) := by
  rw [totalSplit] at h
  constructor <;> intro h' <;> linarith

theorem overdraw :
    10 * ((-2 : ℤ) + (-2))^2 + 2 * ((-1 : ℤ) + (-1))^2 > 3 * (10+10+12+12) := by
  norm_num

theorem addressParity (r s common dist : ℕ) (h : dist + 2*common = r+s) :
    (-1 : ℤ)^r * (-1)^s = (-1)^dist := by
  rw [← pow_add, ← h, pow_add, pow_mul]
  norm_num

theorem evenLoss (dist : ℕ) (he : Even dist) :
    (-1 : ℤ)^dist ≠ -1 := by
  obtain ⟨k,h⟩ := he
  rw [h, ← two_mul, pow_mul]
  norm_num

def key (d : ℕ) := (16*(d-193)/193, d%6, ([2,3,5,7,11,13] : List ℕ).map (fun p => d%p == 0))

theorem sameAddress : key 317 = key 323 ∧ 334^2 ≤ 3*(193:ℕ)^2 ∧
    3*(193:ℕ)^2 < 335^2 ∧ 193 < (317:ℕ) ∧ 317 < (323:ℕ) ∧ 323 ≤ (334:ℕ) := by
  decide

theorem opposite : moebius 317 = -1 ∧ moebius 323 = 1 := by
  constructor
  · exact moebius_apply_prime (by decide +kernel)
  · rw [show (323:ℕ) = 17*19 by decide, IsMultiplicative.map_mul_of_coprime isMultiplicative_moebius
      (show Nat.Coprime 17 19 by decide +kernel), moebius_apply_prime (show Nat.Prime 17 by decide +kernel),
      moebius_apply_prime (show Nat.Prime 19 by decide +kernel)]
    norm_num

theorem strip : moebius 233 + moebius 235 = 0 := by
  rw [show (235:ℕ) = 5*47 by decide, IsMultiplicative.map_mul_of_coprime isMultiplicative_moebius
      (show Nat.Coprime 5 47 by decide +kernel), moebius_apply_prime (show Nat.Prime 5 by decide +kernel),
      moebius_apply_prime (show Nat.Prime 47 by decide +kernel), moebius_apply_prime (show Nat.Prime 233 by decide +kernel)]
  norm_num

def row (U : ℕ → ℤ) (d : ℕ) :=
  U 334 - U 193 + U (min 334 (2*193^2/d)) - U (max 193 (3*193^2/(2*d)))

theorem sameRow (U : ℕ → ℤ) (hu : U 235 - U 230 = moebius 233 + moebius 235) :
    row U 317 = row U 323 := by
  rw [strip] at hu
  change U 334 - U 193 + U 235 - U 193 = U 334 - U 193 + U 230 - U 193
  linarith

theorem cancel (U : ℕ → ℤ) (hu : U 235 - U 230 = moebius 233 + moebius 235)
    (probe : ℤ → ℤ) :
    moebius 317 * probe (row U 317) + moebius 323 * probe (row U 323) = 0 := by
  rw [sameRow U hu, opposite.1, opposite.2]
  ring

theorem noDecoder : ¬ ∃ g : ℕ × ℕ × List Bool → ℤ,
    g (key 317) = moebius 317 ∧ g (key 323) = moebius 323 := by
  rintro ⟨g,h,k⟩
  rw [sameAddress.1, opposite.1] at h
  rw [opposite.2] at k
  omega

def prefix6 : ℕ → ℤ
  | 0 => 0
  | k+1 => prefix6 k + (if Nat.Coprime (k+1) 6 then moebius (k+1) else 0)

theorem stripPrefix : prefix6 235 - prefix6 230 = moebius 233 + moebius 235 := by
  have inc (k : ℕ) : prefix6 (k+1) = prefix6 k +
      (if Nat.Coprime (k+1) 6 then moebius (k+1) else 0) := by rfl
  rw [inc 234, inc 233, inc 232, inc 231, inc 230]
  norm_num [Nat.coprime_iff_gcd_eq_one, Nat.gcd]
  ring

theorem actualCancel (probe : ℤ → ℤ) :
    moebius 317 * probe (row prefix6 317) + moebius 323 * probe (row prefix6 323) = 0 := by
  exact cancel prefix6 stripPrefix probe

theorem pairBudget (E D R P : ℤ) (h : D = R + 2*P) :
    E ≤ 3*D ↔ E - 3*R ≤ 6*P := by
  omega

theorem defect (f : Fin 16 → ℤ) :
    (∑ i, ∑ j, (f i - f j)^2) = 32 * (∑ i, (f i)^2) - 2 * (∑ i, f i)^2 := by
  have one (i : Fin 16) : (∑ j, (f i - f j)^2) =
      16 * (f i)^2 - 2 * f i * (∑ j, f j) + ∑ j, (f j)^2 := by
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    simp
  simp_rw [one, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum]
  simp
  ring

theorem defectTest (E D Q Z : ℤ) (h : Z = 32*Q - 2*E) :
    E ≤ 3*D ↔ 32*Q - 6*D ≤ Z := by
  omega

end VernierBudget

#print axioms VernierBudget.phaseSplit
#print axioms VernierBudget.totalSplit
#print axioms VernierBudget.exactTest
#print axioms VernierBudget.overdraw
#print axioms VernierBudget.addressParity
#print axioms VernierBudget.evenLoss
#print axioms VernierBudget.sameAddress
#print axioms VernierBudget.opposite
#print axioms VernierBudget.strip
#print axioms VernierBudget.sameRow
#print axioms VernierBudget.cancel
#print axioms VernierBudget.noDecoder
#print axioms VernierBudget.stripPrefix
#print axioms VernierBudget.actualCancel
#print axioms VernierBudget.pairBudget
#print axioms VernierBudget.defect
#print axioms VernierBudget.defectTest
