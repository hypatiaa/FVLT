import Square44
open Rect43 Finset Trim39
open scoped Classical
namespace Prime46
theorem exclude {L g t u p : ℕ} (hu : u ∈ band L g t)
    (hp : p.Prime) (h : p ∣ u*(u+t)) : ¬p ∣ 6*g*t := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
  have he := (mem_filter.mp ha).2.2.2.2
  have no : ∀ x y : ℕ, x.Coprime y → p ∣ x → p ∣ y → False := by
    intro x y hxy hx hy
    have e := Nat.dvd_gcd hx hy
    rw [hxy] at e
    exact hp.not_dvd_one e
  intro hk
  rcases hp.dvd_mul.mp h with f|f <;> rcases hp.dvd_mul.mp hk with k|k
  · exact no _ _ he.2.2.1 f k
  · exact no _ _ he.2.2.2.2 f (dvd_add f k)
  · exact no _ _ he.2.2.2.1 f k
  · exact no _ _ he.2.2.2.2 ((Nat.dvd_add_iff_left k).mpr f) f

theorem gate {L g t d u p : ℕ} (hu : u ∈ band L g t)
    (hv : u+d*L ∈ band L g t) (hp : p.Prime)
    (h : ¬ (p ∣ u*(u+t) ↔ p ∣ (u+d*L)*(u+d*L+t))) :
    ¬p ∣ 6*g*t*(d*L) := by
  intro hk
  rcases hp.dvd_mul.mp hk with k|k
  · exact h ⟨fun f => (exclude hu hp f k).elim, fun f => (exclude hv hp f k).elim⟩
  · apply h
    rw [hp.dvd_mul,hp.dvd_mul,show u+d*L+t = u+t+d*L by omega,
      ← Nat.dvd_add_iff_left k, ← Nat.dvd_add_iff_left k]
#print axioms gate
end Prime46
