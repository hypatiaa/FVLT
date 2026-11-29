import FVLTArithmeticMovesV1

/-! Finite, atom-specific prime-support coordinates with an explicit inverse. -/
namespace FVLT.FinitePrimeProductV1
open DivisorAtlasV1
noncomputable section

abbrev PrimeIndex (N : ℕ) := ↥N.factorization.support
abbrev Box (N : ℕ) := (p : PrimeIndex N) → Fin (N.factorization p.val + 1)

theorem index_prime {N : ℕ} (p : PrimeIndex N) : p.val.Prime := by
  apply Nat.prime_of_mem_primeFactors
  simpa using p.property

def restrict {N : ℕ} (f : ExponentGrid N) : Box N :=
  fun p => ⟨f.val p.val,Nat.lt_succ_of_le (f.property p.val)⟩

def extendValues {N : ℕ} (v : Box N) (p : ℕ) : ℕ :=
  if h : p ∈ N.factorization.support then (v ⟨p,h⟩).val else 0

def extend {N : ℕ} (v : Box N) : ExponentGrid N :=
  ⟨Finsupp.onFinset N.factorization.support (extendValues v) (by
    intro p h
    by_contra hn
    exact h (by rw [extendValues,dite_eq_right hn])),by
      intro p
      change extendValues v p ≤ N.factorization p
      by_cases h : p ∈ N.factorization.support
      · rw [extendValues,dite_eq_left h]
        exact Nat.le_of_lt_succ (v ⟨p,h⟩).isLt
      · rw [extendValues,dite_eq_right h]
        exact Nat.zero_le _⟩

@[simp] theorem extend_at {N : ℕ} (v : Box N) (p : PrimeIndex N) :
    (extend v).val p.val = (v p).val := by
  change extendValues v p.val = _
  rw [extendValues,dite_eq_left p.property]

theorem extend_restrict {N : ℕ} (f : ExponentGrid N) : extend (restrict f) = f := by
  apply Subtype.ext
  apply Finsupp.ext
  intro p
  change extendValues (restrict f) p = f.val p
  by_cases h : p ∈ N.factorization.support
  · rw [extendValues,dite_eq_left h]
    rfl
  · have hz : N.factorization p = 0 := Finsupp.notMem_support_iff.mp h
    have hf : f.val p = 0 := Nat.eq_zero_of_le_zero (hz ▸ f.property p)
    rw [extendValues,dite_eq_right h,hf]

theorem restrict_extend {N : ℕ} (v : Box N) : restrict (extend v) = v := by
  funext p
  apply Fin.ext
  exact extend_at v p

def finiteOrderIso (N : ℕ) : ExponentGrid N ≃o Box N where
  toFun := restrict
  invFun := extend
  left_inv := extend_restrict
  right_inv := restrict_extend
  map_rel_iff' := by
    intro f g
    change (∀ p : PrimeIndex N, (restrict f p).val ≤ (restrict g p).val) ↔ f.val ≤ g.val
    constructor
    · intro h p
      by_cases hp : p ∈ N.factorization.support
      · exact h ⟨p,hp⟩
      · have hz : N.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
        have hf : f.val p = 0 := Nat.eq_zero_of_le_zero (hz ▸ f.property p)
        simp [hf]
    · intro h p
      exact h p.val

def divisorBoxIso {N : ℕ} (hN : N ≠ 0) : Divisor N ≃o Box N :=
  (divisorOrderIso hN).trans (finiteOrderIso N)

theorem divisor_box_coordinate {N : ℕ} (hN : N ≠ 0) (d : Divisor N)
    (p : PrimeIndex N) : (divisorBoxIso hN d p).val = d.val.factorization p.val := rfl

theorem divisor_count {N : ℕ} [NeZero N] :
    Fintype.card (Divisor N) = ∏ p : PrimeIndex N, (N.factorization p.val+1) := by
  rw [Fintype.card_congr (divisorBoxIso (NeZero.ne N)).toEquiv,Fintype.card_pi]
  simp

theorem box_one_unique (v w : Box 1) : v=w := by
  funext p
  have h := p.property
  simp at h

end
end FVLT.FinitePrimeProductV1
