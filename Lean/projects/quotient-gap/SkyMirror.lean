import SkyLift
open SkyLift
open scoped ComplexConjugate
noncomputable section
namespace SkyMirror

theorem conjugate (z : ℂ) : cusp (conj z) = conj (cusp z) := by
  simp [cusp,map_ofNat]

theorem reverse (z : ℂ) : (cusp (conj z)).im = -(cusp z).im := by
  rw [conjugate,Complex.conj_im]

theorem blind (z : ℂ) : mix (conj z) = mix z := by
  have h := radial (conj z)
  rw [Complex.conj_re,Complex.norm_conj] at h
  linarith [radial z]

theorem half (z : ℂ) : cusp (conj z) = cusp (-z) ↔
    (conj z + z) * (2-conj z+z) = 0 := by
  rw [← sub_eq_zero,gap]
  simp

def mirrored (n p q : ℕ) := p+q=4*n^2

theorem unique (n p q r : ℕ) (h : mirrored n p q) (g : mirrored n p r) : q=r := by
  exact Nat.add_left_cancel (h.trans g.symm)

theorem gate (n p q : ℕ) (h : mirrored n p q) :
    (3*n^2 < 2*p ∧ 2*p < 4*n^2) ↔ (4*n^2 < 2*q ∧ 2*q < 5*n^2) := by
  unfold mirrored at h
  omega

theorem centered (n p q : ℕ) (h : mirrored n p q) (hn : 0 < n) :
    ((p:ℝ)/(2*n^2)-1) = -((q:ℝ)/(2*n^2)-1) := by
  have e : (p:ℝ)+q=4*n^2 := by exact_mod_cast (show p+q=4*n^2 from h)
  field_simp
  linarith

theorem outside (n a b c d : ℕ) (h : mirrored n (a*b) (c*d)) (odd : Odd (a*b))
    (active : 3*n^2 < 2*a*b ∧ 2*a*b ≤ 4*n^2) :
    AxisDepth.strip n a b = 2 ∧ AxisDepth.strip n c d = 1 := by
  have e : a*b ≠ 2*n^2 := by
    obtain ⟨k,hk⟩ := odd
    omega
  have z := (gate _ _ _ h).mp (by simp only [mul_assoc] at active; omega)
  unfold AxisDepth.strip
  rw [ite_eq_left active,ite_eq_right (by simp only [mul_assoc]; omega : ¬(3*n^2 < 2*c*d ∧ 2*c*d ≤ 4*n^2))]
  norm_num

theorem noAnchor (n a b d : ℕ) (sf : Squarefree a) (l : n < a) (u : a < 2*n) :
    ¬ mirrored n (a*b) (a*d) := by
  intro h
  have dv : a ∣ (2*n)^2 := by
    refine ⟨b+d,?_⟩
    rw [mul_add,show a*b+a*d=4*n^2 from h]
    ring
  obtain ⟨k,hk⟩ := (sf.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp dv
  by_cases v : k ≤ 1
  · have e := Nat.mul_le_mul_left a v
    omega
  · have e := Nat.mul_le_mul_left a (show 2 ≤ k by omega)
    omega

theorem separate (n a b c d : ℕ) (sa : Squarefree a) (sb : Squarefree b)
    (la : n < a) (ua : a < 2*n) (lb : n < b) (ub : b < 2*n)
    (h : mirrored n (a*b) (c*d)) : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl
    exact noAnchor n a b d sa la ua h
  · rintro rfl
    exact noAnchor n a b c sa la ua (by rwa [Nat.mul_comm a c])
  · rintro rfl
    exact noAnchor n b a d sb lb ub (by rwa [Nat.mul_comm b a])
  · rintro rfl
    exact noAnchor n b a c sb lb ub (by rwa [Nat.mul_comm b a,Nat.mul_comm b c])

theorem collision :
    mirrored 900 (905*1355) (1295*1555) ∧ mirrored 900 (905*1523) (1237*1505) ∧
    3*900^2 < 2*905*1355 ∧ 2*905*1355 < 2*905*1523 ∧ 2*905*1523 < 4*900^2 := by
  unfold mirrored
  decide

theorem imbalance (s : ℤ) : 2*s + 1*(-s) = s := by ring

end SkyMirror
#print axioms SkyMirror.collision
#print axioms SkyMirror.imbalance
#print axioms SkyMirror.conjugate
#print axioms SkyMirror.reverse
#print axioms SkyMirror.blind
#print axioms SkyMirror.half
#print axioms SkyMirror.unique
#print axioms SkyMirror.gate
#print axioms SkyMirror.centered
#print axioms SkyMirror.outside
#print axioms SkyMirror.noAnchor
#print axioms SkyMirror.separate
