import Parity43
open Rect43 Finset Trim39
open scoped Classical
namespace Shift44
theorem corner {u t s : ℕ} (a : ¬3 ∣ u) (b : ¬3 ∣ u+t)
    (c : ¬3 ∣ u+s) (d : ¬3 ∣ u+s+t) : 3 ∣ t ∨ 3 ∣ s := by omega

theorem units {L g t u : ℕ} (hu : u ∈ band L g t) :
    (¬3 ∣ u) ∧ (¬3 ∣ u+t) := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
  have he := (mem_filter.mp ha).2.2.2.2
  have hd : 3 ∣ 6*g := dvd_mul_of_dvd_left (by decide) g
  have f : ∀ n : ℕ, n.Coprime (6*g) → ¬3 ∣ n := by
    intro n hn h
    have hh := Nat.dvd_gcd h hd
    rw [hn] at hh
    exact (by decide : ¬3 ∣ 1) hh
  exact ⟨f _ he.2.2.1, f _ he.2.2.2.1⟩

theorem support {L g t u d : ℕ} (hL : ¬3 ∣ L)
    (hu : u ∈ band L g t) (hv : u+d*L ∈ band L g t) : 3 ∣ t ∨ 3 ∣ d := by
  obtain ⟨a,b⟩ := units hu
  obtain ⟨c,e⟩ := units hv
  exact (corner a b c e).imp_right fun h =>
    ((Nat.prime_three.dvd_mul).mp h).resolve_right hL

theorem physical (u d L g : ℕ) (hl : 0 < L) :
    g*(u+d*L)/L = g*u/L + g*d := by
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ hl]
#print axioms support
#print axioms physical
end Shift44
