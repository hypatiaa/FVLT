module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic

/-! Exact radix encoding of a bounded finite vector without per-lane arithmetic certificates. -/

@[expose] public section

open scoped BigOperators

namespace FVLT.PhaseAwarePanels.FirstPanel.SharedShorts

def radix : ℕ := Nat.shiftLeft 1 4608
def encode (base : ℕ) (f : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range m, f k * base^k

def digit (base p k : ℕ) : ℕ := p / base^k % base

theorem radix_pos : 0 < radix := by decide

theorem encode_add (base : ℕ) (f g : ℕ → ℕ) (m : ℕ) :
    encode base (fun k => f k + g k) m = encode base f m + encode base g m := by
  simp only [encode, add_mul, Finset.sum_add_distrib]

private theorem encode_succ_head (base : ℕ) (f : ℕ → ℕ) (m : ℕ) :
    encode base f (m+1) = f 0 + base * encode base (fun k => f (k+1)) m := by
  rw [encode, Finset.sum_range_succ', encode, Finset.mul_sum]
  simp only [pow_zero, mul_one]
  rw [Nat.add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [pow_succ]
  ac_rfl

/-- Decode a coefficient from any radix representation whose lanes have no carry. -/
theorem digit_encode {base : ℕ} (hbase : 0 < base) {f : ℕ → ℕ} {k m : ℕ}
    (hk : k < m) (h : ∀ j < m, f j < base) :
    digit base (encode base f m) k = f k := by
  induction k generalizing m f with
  | zero =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [encode_succ_head, digit, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (h 0 hk)]
  | succ k ih =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [encode_succ_head, digit, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hbase, Nat.div_eq_of_lt (h 0 (by omega)), zero_add]
      exact ih (f := fun j => f (j+1)) (m := m) (by omega)
        (fun j hj => h _ (by omega))

/-- Horner encoding of the first m powers. -/
def geometric (z : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => 1 + z * geometric z m

theorem encode_powers (base x u m : ℕ) :
    encode base (fun j => u * x ^ j) m = u * geometric (base*x) m := by
  induction m with
  | zero => simp [encode, geometric]
  | succ m ih =>
      rw [encode_succ_head, geometric, Nat.mul_add, Nat.mul_one]
      simp only [pow_zero, Nat.mul_one]
      congr 1
      have h : encode base (fun k => u * x ^ (k+1)) m =
          x * encode base (fun k => u * x^k) m := by
        simp only [encode, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [pow_succ]
        ac_rfl
      rw [h, ih]
      ac_rfl

end FVLT.PhaseAwarePanels.FirstPanel.SharedShorts
