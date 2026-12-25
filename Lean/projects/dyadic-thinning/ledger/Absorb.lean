import Joint
namespace WindCap.Gram
theorem seeds (u : ℤ) (lo : 527 ≤ u) (hi : u ≤ 558) :
    ∃ a b : ℕ, a ≤ 31 ∧ b ≤ 31 ∧ a+b = 31 ∧ 17*(a : ℤ)+18*(b : ℤ) = u := by
  exact ⟨(558-u).toNat,(u-527).toNat, by omega,by omega,by omega,by omega⟩
theorem slotSquare {α β : Type} [Fintype α] [Fintype β]
    (h : Fintype.card α ≤ Fintype.card β ^ 2) :
    Nonempty (α ↪ β × β) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa [Fintype.card_prod, sq] using h
#print axioms seeds
#print axioms slotSquare
end WindCap.Gram
