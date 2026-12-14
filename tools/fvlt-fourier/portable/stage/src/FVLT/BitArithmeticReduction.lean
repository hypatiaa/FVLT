import FVLT.ConstructibleInitial

/-! Reduction of Ackermann bit membership to arithmetic definability of the
graph of `n ↦ 2 ^ n`. -/
namespace FVLT.PrimeBoundary.Hierarchy.Constructible

open FVLT.PrimeBoundary.Hierarchy.Arith
open Formula
open scoped Classical

set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

lemma testBit_true_iff_div (n m : ℕ) :
    n.testBit m = true ↔ (n / 2 ^ m) % 2 = 1 := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  simp [Nat.one_and_eq_mod_two, Nat.mod_two_of_bodd]

lemma testBit_true_iff (n m : ℕ) :
    n.testBit m = true ↔
      ∃ q r, n = q * 2 ^ m + r ∧ r < 2 ^ m ∧ q % 2 = 1 := by
  rw [testBit_true_iff_div]
  constructor
  · intro h
    refine ⟨n / 2 ^ m, n % 2 ^ m, ?_, Nat.mod_lt _ (by positivity), h⟩
    rw [mul_comm]
    exact (Nat.div_add_mod n (2 ^ m)).symm
  · rintro ⟨q, r, hqr, hr, hq⟩
    have hdiv : n / 2 ^ m = q := by
      apply Nat.div_eq_of_lt_le (k := q) (n := 2 ^ m) (m := n)
      · rw [hqr]
        omega
      · rw [hqr, Nat.add_mul, Nat.one_mul]
        omega
    rw [hdiv]
    exact hq

lemma holds_some_conj (i : ℕ) (a b : Formula) (ρ : ℕ → ℕ) :
    holds (someNat i (conjunction a b)) ρ ↔
      ∃ x, holds a (Function.update ρ i x) ∧ holds b (Function.update ρ i x) := by
  simp [holds, holds_conjunction]

/-- `ltF i j` says that variable `i` is smaller than variable `j`. -/
def ltF (i j : ℕ) : Formula :=
  let k := max i j + 1
  someNat k (conjunction (plus i k j) (neg (numeral k 0)))

lemma holds_ltF (i j : ℕ) (ρ : ℕ → ℕ) :
    holds (ltF i j) ρ ↔ ρ i < ρ j := by
  simp only [ltF, holds_some_conj, holds]
  have hi : i ≠ max i j + 1 := by omega
  have hj : j ≠ max i j + 1 := by omega
  simp [Function.update, hi, hj]
  constructor
  · rintro ⟨k, hsum, hk⟩
    omega
  · intro h
    exact ⟨ρ j - ρ i, by omega, by omega⟩

/-- `oddF q` says that variable `q` is odd. -/
def oddF (q : ℕ) : Formula :=
  let a := q + 1
  let one := q + 2
  let d := q + 3
  someNat a (someNat one (someNat d
    (conjunction (numeral one 1)
      (conjunction (plus a a d) (plus d one q)))))

lemma holds_oddF (q : ℕ) (ρ : ℕ → ℕ) :
    holds (oddF q) ρ ↔ ρ q % 2 = 1 := by
  simp only [oddF, holds_some_conj, holds_conjunction, holds]
  have h1 : q ≠ q + 1 := by omega
  have h2 : q ≠ q + 2 := by omega
  have h3 : q ≠ q + 3 := by omega
  simp [Function.update, h1, h2, h3]
  constructor
  · rintro ⟨n, hn⟩
    omega
  · intro h
    exact ⟨ρ q / 2, by omega⟩

/-- `Pow2Arithmetic` says that the graph of `n ↦ 2 ^ n` is arithmetical in the
project's relational formula language. -/
def Pow2Arithmetic : Prop :=
  ∃ p : ℕ → ℕ → Formula, ∀ i j ρ, holds (p i j) ρ ↔ ρ j = 2 ^ (ρ i)

/-- Arithmetic formula for Ackermann bit membership, assuming the graph of
`n ↦ 2 ^ n` is arithmetical. -/
def bitFormula (p : ℕ → ℕ → Formula) (i j : ℕ) : Formula :=
  let k := max i j + 1
  let q := k + 1
  let r := q + 1
  let t := r + 1
  someNat k (someNat q (someNat r (someNat t
    (conjunction (p i k)
      (conjunction (times q k t)
        (conjunction (plus t r j)
          (conjunction (ltF r k) (oddF q))))))))

lemma holds_bitFormula (p : ℕ → ℕ → Formula)
    (hp : ∀ i j ρ, holds (p i j) ρ ↔ ρ j = 2 ^ (ρ i))
    (i j : ℕ) (ρ : ℕ → ℕ) :
    holds (bitFormula p i j) ρ ↔ (ρ j).testBit (ρ i) = true := by
  rw [testBit_true_iff]
  simp only [bitFormula, holds_conjunction, holds]
  set k := max i j + 1
  set q := k + 1
  set r := q + 1
  set t := r + 1
  have hik : i ≠ k := by omega
  have hjk : j ≠ k := by omega
  have hiq : i ≠ q := by omega
  have hjq : j ≠ q := by omega
  have hir : i ≠ r := by omega
  have hjr : j ≠ r := by omega
  have hit : i ≠ t := by omega
  have hjt : j ≠ t := by omega
  have hqk : q ≠ k := by omega
  have hrk : r ≠ k := by omega
  have hrq : r ≠ q := by omega
  have htk : t ≠ k := by omega
  have htq : t ≠ q := by omega
  have htr' : t ≠ r := by omega
  simp [Function.update, hik, hjk, hiq, hjq, hir, hjr, hit, hjt,
    hqk, hrk, hrq, htk, htq, htr', Ne.symm hqk, Ne.symm hrk, Ne.symm hrq,
    Ne.symm htk, Ne.symm htq, Ne.symm htr', hp, holds_ltF, holds_oddF]
  constructor
  · rintro ⟨Q, R, hsum, hr, hq⟩
    exact ⟨Q, R, hsum.symm, hr, hq⟩
  · rintro ⟨Q, R, hqr, hr, hq⟩
    exact ⟨Q, R, hqr.symm, hr, hq⟩

/-- The only remaining arithmetization step for Ackermann membership is the
graph of `n ↦ 2 ^ n`. -/
theorem bitArithmetic_of_pow2 (h : Pow2Arithmetic) : BitArithmetic := by
  obtain ⟨p, hp⟩ := h
  refine ⟨bitFormula p, ?_⟩
  intro i j ρ
  rw [holds_bitFormula p hp i j ρ, hfMem_iff_testBit]

end FVLT.PrimeBoundary.Hierarchy.Constructible