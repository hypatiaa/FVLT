import VernierTransfer
open Finset
namespace SignedBalance
abbrev V := Fin 36 → ℤ
def E (v : V) := ∑ i, (v i)^2
def readout (R : Finset ℕ) (w : ℕ → V) : V := fun i => ∑ b ∈ R, w b i
def count (R : Finset ℕ) (w : ℕ → V) (z : ℤ) (i : Fin 36) : ℤ :=
  ((R.filter fun b => w b i = z).card : ℤ)
variable (R : Finset ℕ) (w : ℕ → V)
theorem balance (unit : ∀ b ∈ R, ∀ i, -1 ≤ w b i ∧ w b i ≤ 1) (i : Fin 36) :
    readout R w i = count R w 1 i - count R w (-1) i := by
  have aux (z : ℤ) : count R w z i = ∑ b ∈ R, if w b i = z then (1:ℤ) else 0 := by
    rw [← sum_filter]
    simp [count]
  rw [aux,aux,← sum_sub_distrib]
  apply sum_congr rfl
  intro b hb
  have := unit b hb i
  split_ifs <;> omega

theorem energy (unit : ∀ b ∈ R, ∀ i, -1 ≤ w b i ∧ w b i ≤ 1) :
    E (readout R w) = ∑ i, (count R w 1 i - count R w (-1) i)^2 := by
  unfold E
  simp_rw [balance R w unit]
theorem zero (unit : ∀ b ∈ R, ∀ i, -1 ≤ w b i ∧ w b i ≤ 1) :
    E (readout R w) = 0 ↔ ∀ i, count R w 1 i = count R w (-1) i := by
  rw [energy R w unit, sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  simp [sub_eq_zero]
#print axioms balance
#print axioms energy
#print axioms zero
end SignedBalance
