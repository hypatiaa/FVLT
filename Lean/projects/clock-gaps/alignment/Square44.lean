import Third44
open Rect43 Finset Trim39
open scoped Classical
namespace Shift44

theorem commute (u t s : ℕ) : u+t+s = u+s+t := by omega

theorem defect (u t s : ℕ) :
    (u+t)*(u+s) = u*(u+s+t)+t*s := by ring

theorem nonsquare {a b : ℕ} (hb : Squarefree b) (ha : 0 < a) (hlt : a < b) :
    ¬ ∃ z : ℕ, a*b = z^2 := by
  rintro ⟨z,h⟩
  have hz : b ∣ z := (hb.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (h ▸ dvd_mul_left b a)
  obtain ⟨k,hk⟩ := hz
  have e : a = b*k^2 := by
    apply mul_right_cancel₀ (by omega : b ≠ 0)
    rw [h,hk]; ring
  exact (not_le_of_gt hlt) (Nat.le_of_dvd ha ⟨_,e⟩)

theorem horizontal {L g t u : ℕ} (hu : u ∈ band L g t) : Squarefree (u*(u+t)) := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
  have he := (mem_filter.mp ha).2.2.2.2
  exact (Nat.squarefree_mul he.2.2.2.2).mpr ⟨he.1,he.2.1⟩

theorem noToggle {L g t u v : ℕ} (hu : u ∈ band L g t) (hv : v ∈ band L g t)
    (hlt : u < v) : ¬ ∃ z : ℕ, u*(u+t)*(v*(v+t)) = z^2 :=
  nonsquare (horizontal hv) (Nat.pos_of_ne_zero (horizontal hu).ne_zero)
    (Nat.mul_lt_mul_of_lt_of_lt hlt (by omega))

#print axioms noToggle
end Shift44
