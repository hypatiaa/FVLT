import FourierHelix
import Mathlib
open FourierHelix
namespace PanelOrbit
-- p,q are the signed primitive winding numbers, P is the proposed return time.
def returns (p q : ℤ) (P s : ℝ) : Prop :=
  phase (2 * p * (s/P)) = 1 ∧ phase (2 * q * (s/P)) = 1

theorem returns_iff {p q : ℤ} (h : IsCoprime p q) {P : ℝ} (hP : 0 < P) (s : ℝ) :
    returns p q P s ↔ ∃ k : ℤ, s = k * P := by
  rw [returns, phase_eq_one_iff, phase_eq_one_iff]
  constructor
  · rintro ⟨⟨m,hm⟩,⟨n,hn⟩⟩
    obtain ⟨a,b,hab⟩ := h
    have e : (a:ℝ)*p + (b:ℝ)*q = 1 := by exact_mod_cast hab
    refine ⟨a*m+b*n, ?_⟩
    rw [← div_eq_iff hP.ne']
    push_cast
    linear_combination (a:ℝ)/2 * hm + (b:ℝ)/2 * hn - (s/P) * e
  · rintro ⟨k,rfl⟩
    rw [mul_div_cancel_right₀ _ hP.ne']
    exact ⟨⟨p*k, by push_cast; ring⟩, ⟨q*k, by push_cast; ring⟩⟩

theorem first_return {p q : ℤ} (h : IsCoprime p q) {P : ℝ} (hP : 0 < P) :
    IsLeast {s : ℝ | 0 < s ∧ returns p q P s} P := by
  refine ⟨⟨hP,(returns_iff h hP P).2 ⟨1,by simp⟩⟩, ?_⟩
  rintro s ⟨hs,hr⟩
  obtain ⟨k,rfl⟩ := (returns_iff h hP s).1 hr
  have hk : (0:ℝ) < k := pos_of_mul_pos_left hs hP.le
  have hi : (0:ℤ) < k := by exact_mod_cast hk
  have hi' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  exact le_mul_of_one_le_left hP.le hi'

theorem gearbox (N L g s : ℝ) (hn : 0 < N) (hl : 0 < L) (hg : 0 < g)
    (p q : ℤ) (h : IsCoprime p q) :
    (phase (g*p*s/(N*L)) = 1 ∧ phase (g*q*s/(N*L)) = 1) ↔
    ∃ k : ℤ, s = k * (2*N*L/g) := by
  rw [← returns_iff h (show 0 < 2*N*L/g by positivity), returns]
  have r (w : ℤ) : g*w*s/(N*L) = 2*w*(s/(2*N*L/g)) := by field_simp
  rw [r p, r q]
end PanelOrbit
#print axioms PanelOrbit.gearbox
#print axioms PanelOrbit.first_return
