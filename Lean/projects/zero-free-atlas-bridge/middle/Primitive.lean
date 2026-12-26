import ZeroDomains
open DirichletCharacter
namespace ZeroFreeAtlas

def PrimitiveMiddle : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, (1/2 : ℝ) < s.re → s.re ≤ 7/8 → LFunction χ s ≠ 0

theorem primitive_iff : MiddleStrip ↔ PrimitiveMiddle := by
  constructor
  · intro h q hq χ _ s lo hi
    exact h q χ s lo hi (.inr (by intro e; rw [e, Complex.one_re] at hi; norm_num at hi))
  intro h q hq χ s lo hi _
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hs : s ≠ 1 := by intro e; rw [e, Complex.one_re] at hi; norm_num at hi
  have eq := LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter (s := s) (.inr hs)
  rw [changeLevel_primitiveCharacter] at eq
  rw [eq]
  refine mul_ne_zero (h _ _ χ.primitiveCharacter_isPrimitive s lo hi) ?_
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  have lt : ‖χ.primitiveCharacter p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    apply lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (χ.primitiveCharacter.norm_le_one _))
    rw [Complex.norm_natCast_cpow_of_pos prime.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast prime.one_lt) (by linarith)
  intro hz
  rw [← sub_eq_zero.mp hz, norm_one] at lt
  exact lt_irrefl _ lt
#print axioms primitive_iff
end ZeroFreeAtlas
