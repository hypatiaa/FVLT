import CapacityPool
open Finset ArithmeticFunction
namespace CommonPair
theorem edge (a b r : ℕ) (ha : a.Coprime r) (hb : b.Coprime r)
    (neg : moebius a = -moebius b) :
    moebius (a*r) = -moebius (b*r) := by
  rw [StopRule.stripped a r ha, StopRule.stripped b r hb, neg, neg_mul]

theorem residual (U R : Finset ℕ) (sub : R ⊆ U)
    (a r τ : ℕ → ℕ)
    (data : ∀ b ∈ U, b = a b * r b ∧ (a b).Coprime (r b))
    (pair : ∀ b ∈ U \ R, τ b ∈ U \ R ∧ τ (τ b) = b ∧ τ b ≠ b ∧
       r (τ b) = r b ∧ moebius (a (τ b)) = -moebius (a b)) :
    (∑ b ∈ U, moebius b) = ∑ b ∈ R, moebius b := by
  have perm : (∑ b ∈ U \ R, moebius b) = ∑ b ∈ U \ R, -moebius b := by
    refine sum_bij (fun b _ => τ b) (fun b h => (pair b h).1) ?_ ?_ ?_
    · intro b h c k eq
      exact (pair b h).2.1.symm.trans ((congrArg τ eq).trans (pair c k).2.1)
    · intro b h
      exact ⟨τ b, (pair b h).1, (pair b h).2.1⟩
    · intro b h
      obtain ⟨ht,_,_,hr,hm⟩ := pair b h
      obtain ⟨e,c⟩ := data b (mem_sdiff.mp h).1
      obtain ⟨f,d⟩ := data (τ b) (mem_sdiff.mp ht).1
      rw [hr] at f d
      exact (congrArg moebius e).trans ((edge _ _ _ c d (by rw [hm,neg_neg])).trans
        (congrArg (fun x => -moebius x) f.symm))
  rw [sum_neg_distrib] at perm
  have add := sum_sdiff (f := fun x => moebius x) sub
  omega

theorem bare (l u b c k : ℕ) (width : u ≤ 2*l) (lo : l < b)
    (hi : c ≤ u) (eq : c = k*b) (pos : 0 < k) : c = b := by
  by_cases h : k = 1
  · simp [eq,h]
  have := Nat.mul_le_mul_right b (show 2 ≤ k by omega)
  omega
#print axioms edge
#print axioms residual
#print axioms bare
end CommonPair
