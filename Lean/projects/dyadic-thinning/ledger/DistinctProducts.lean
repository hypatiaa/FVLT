import ResidualPool
open Finset ArithmeticFunction
namespace StopRule
def productOf (z : ℕ × ℕ × ℕ) := z.1*(z.2.1*z.2.2)
theorem dedup (T : Finset ℕ) (r : ℕ → ℕ) (pool : Finset (ℕ × ℕ × ℕ))
    (cover : ∀ b ∈ T, ¬(r b).Prime → ∃ z ∈ pool, productOf z = b) :
    (T.filter fun b => ¬(r b).Prime).card ≤ (pool.image productOf).card ∧
    (pool.image productOf).card ≤ pool.card := by
  refine ⟨card_le_card ?_, card_image_le⟩
  intro b hb
  obtain ⟨h,c⟩ := mem_filter.mp hb
  exact mem_image.mpr (cover b h c)

theorem exactFilter (T : Finset ℕ) (a r : ℕ → ℕ) (pool : Finset (ℕ × ℕ × ℕ))
    (cover : ∀ b ∈ T, ¬(r b).Prime → ∃ z ∈ pool, productOf z = b ∧ z.1 = a b)
    (factor : ∀ b ∈ T, a b * r b = b ∧ 0 < a b)
    (valid : ∀ z ∈ pool, 1 < z.2.1 ∧ 1 < z.2.2) :
    T.filter (fun b => ¬(r b).Prime) =
      T.filter (fun b => ∃ z ∈ pool, productOf z = b ∧ z.1 = a b) := by
  ext b
  simp only [mem_filter]
  constructor
  · rintro ⟨hb,hc⟩
    exact ⟨hb,cover b hb hc⟩
  rintro ⟨hb,z,hz,e,ha⟩
  obtain ⟨f,p⟩ := factor b hb
  obtain ⟨i,j⟩ := valid z hz
  unfold productOf at e
  rw [ha] at e
  have g := Nat.eq_of_mul_eq_mul_left p (e.trans f.symm)
  refine ⟨hb,?_⟩
  rw [← g]
  intro prime
  have lt : z.2.1 < z.2.1*z.2.2 := by nlinarith
  rcases (Nat.dvd_prime prime).mp (dvd_mul_right z.2.1 z.2.2) with h|h <;> omega
#print axioms dedup
#print axioms exactFilter
end StopRule
