namespace FVLT.MarkedProductPartitions

/-- The product retains the total multiplicity of a prime but drops its channel. -/
def product (triple : Nat × Nat × Nat) : Nat :=
  triple.1 * triple.2.1 * triple.2.2

def isPrimitiveSum (triple : Nat × Nat × Nat) : Prop :=
  0 < triple.1 ∧ 0 < triple.2.1 ∧ triple.1 + triple.2.1 = triple.2.2 ∧
    Nat.Coprime triple.1 triple.2.1

/-- For primitive sums, the three channels are the marks zero, one and infinity. -/
def primeChannels (p : Nat) (triple : Nat × Nat × Nat) : Bool × Bool × Bool :=
  (p ∣ triple.1, p ∣ triple.2.1, p ∣ triple.2.2)

theorem same_product_different_partition :
    isPrimitiveSum (2, 3, 5) ∧ isPrimitiveSum (1, 5, 6) ∧
    product (2, 3, 5) = 30 ∧ product (1, 5, 6) = 30 ∧
    primeChannels 3 (2, 3, 5) = (false, true, false) ∧
    primeChannels 3 (1, 5, 6) = (false, false, true) := by
  unfold isPrimitiveSum Nat.Coprime product primeChannels
  decide

theorem no_product_channel_recovery (recover : Nat → Bool × Bool × Bool) :
    ¬ ∀ triple, isPrimitiveSum triple → recover (product triple) = primeChannels 3 triple := by
  intro h
  obtain ⟨h₁, h₂, p₁, p₂, c₁, c₂⟩ := same_product_different_partition
  have r₁ := h (2, 3, 5) h₁
  have r₂ := h (1, 5, 6) h₂
  rw [p₁, c₁] at r₁
  rw [p₂, c₂, r₁] at r₂
  cases r₂

theorem repeated_three_reduces_to_one_plus_one :
    3 + 3 = (6 : Nat) ∧ Nat.gcd 3 3 = 3 ∧
    (3 / 3, 3 / 3, 6 / 3) = (1, 1, (2 : Nat)) ∧
    ¬ isPrimitiveSum (3, 3, 6) ∧ isPrimitiveSum (1, 1, 2) := by
  unfold isPrimitiveSum Nat.Coprime
  decide

#print axioms same_product_different_partition
#print axioms no_product_channel_recovery
#print axioms repeated_three_reduces_to_one_plus_one

end FVLT.MarkedProductPartitions
