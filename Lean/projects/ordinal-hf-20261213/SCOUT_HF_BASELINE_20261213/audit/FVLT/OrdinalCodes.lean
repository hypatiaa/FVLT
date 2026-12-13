import FVLT.ConstructibleInitial

/-! The Ackermann codes of the finite von Neumann ordinals. -/
namespace FVLT.PrimeBoundary.Hierarchy.Constructible

open FVLT.PrimeBoundary.Hierarchy.Arith
open scoped Classical

set_option maxHeartbeats 200000

lemma ordinalCode_eq_sum (n : ℕ) :
    ordinalCode n = ∑ k ∈ Finset.range n, 2 ^ (ordinalCode k) := by
  induction n with
  | zero => simp [ordinalCode]
  | succ n ih => simp [ordinalCode, Finset.sum_range_succ, ih]

lemma ordinalCode_lt_succ (n : ℕ) :
    ordinalCode n < ordinalCode (n + 1) := by
  change ordinalCode n < ordinalCode n + 2 ^ (ordinalCode n)
  have h : 0 < 2 ^ (ordinalCode n) := by positivity
  exact Nat.lt_add_of_pos_right h

lemma ordinalCode_strictMono : StrictMono ordinalCode :=
  strictMono_nat_of_lt_succ ordinalCode_lt_succ

lemma ordinalCode_injective : Function.Injective ordinalCode :=
  ordinalCode_strictMono.injective

lemma equivBitIndices_ordinalCode (n : ℕ) :
    Finset.equivBitIndices (ordinalCode n) =
      (Finset.range n).image ordinalCode := by
  rw [ordinalCode_eq_sum]
  change (∑ k ∈ Finset.range n, 2 ^ (ordinalCode k)).bitIndices.toFinset = _
  rw [← Finset.sum_image (s := Finset.range n) (g := ordinalCode)
    (f := fun i => 2 ^ i) ordinalCode_injective.injOn]
  exact Finset.toFinset_bitIndices_sum_two_pow _

lemma hfMem_ordinalCode (m n : ℕ) :
    hfMem m (ordinalCode n) ↔ ∃ k, k < n ∧ ordinalCode k = m := by
  rw [hfMem, equivBitIndices_ordinalCode]
  simp

lemma hfMem_ordinalCode_iff {k n : ℕ} :
    hfMem (ordinalCode k) (ordinalCode n) ↔ k < n := by
  rw [hfMem_ordinalCode]
  constructor
  · rintro ⟨j, hj, heq⟩
    have : j = k := ordinalCode_injective heq
    omega
  · intro h
    exact ⟨k, h, rfl⟩

end FVLT.PrimeBoundary.Hierarchy.Constructible